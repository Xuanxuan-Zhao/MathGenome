import MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.GrowingTests
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.HammingMean
import Mathlib.Data.Finset.Powerset

open scoped Classical

namespace ShiftLimits

private theorem card_binaryCube (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  rw [Fintype.card_pi_const, ZMod.card]

private theorem card_hammingSphere {k : ℕ} (w : Fin k → ZMod 2) (j : ℕ) :
    (Finset.univ.filter (fun v => hammingDist w v = j)).card = k.choose j := by
  let support (v : Fin k → ZMod 2) : Finset (Fin k) :=
    Finset.univ.filter (fun i => w i ≠ v i)
  let wordOf (s : Finset (Fin k)) (i : Fin k) : ZMod 2 :=
    if i ∈ s then w i + 1 else w i
  have from_to (v : Fin k → ZMod 2) : wordOf (support v) = v := by
    have flip : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
    funext i
    by_cases h : w i = v i
    · simp [wordOf, support, h]
    · simpa [wordOf, support, h] using flip (w i) (v i) h
  have to_from (s : Finset (Fin k)) : support (wordOf s) = s := by
    ext i
    by_cases h : i ∈ s <;> simp [support, wordOf, h]
  have support_card (v : Fin k → ZMod 2) : (support v).card = hammingDist w v := by
    rfl
  calc
    _ = ((Finset.univ : Finset (Fin k)).powersetCard j).card := ?_
    _ = _ := by simp [Finset.card_powersetCard]
  refine Finset.card_nbij' support wordOf ?_ ?_ (fun v _ => from_to v)
    (fun s _ => to_from s)
  · intro v hv
    simpa [Finset.mem_powersetCard, support_card] using hv
  · intro s hs
    have hj := (Finset.mem_powersetCard.mp hs).2
    simpa [← support_card, to_from] using hj

private theorem card_binaryHammingBall {k : ℕ} (w : Fin k → ZMod 2) (a : ℕ) :
    (Finset.univ.filter (· ∈ binaryHammingBall w a)).card =
      ∑ j ∈ Finset.range (a + 1), k.choose j := by
  calc
    _ = ∑ j ∈ Finset.range (a + 1),
        ((Finset.univ.filter (· ∈ binaryHammingBall w a)).filter
          (fun v => hammingDist w v = j)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro v hv
      simpa [Finset.mem_filter, GrowingTestsSpec.binaryHammingBall, Nat.lt_succ_iff] using hv
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← card_hammingSphere w j]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨show hammingDist w v ≤ a from h ▸ hja, h⟩⟩

theorem binaryHammingBall_relativeSize : HammingMeanSpec.ballFractionStatement := by
  intro k a _ w
  rw [card_binaryHammingBall, card_binaryCube]
  simp [GrowingTestsSpec.binaryHammingBallFraction]

theorem liouvilleHammingBall_mean : HammingMeanSpec.meanStatement := by
  intro k m a N A _ _
  let reading (n : ℕ) := A.mulVec (liouvilleBitWord m n)
  have swap_counts :
      (∑ w : Fin k → ZMod 2,
        ((Finset.Icc 1 N).filter (fun n => reading n ∈ binaryHammingBall w a)).card) =
      ∑ n ∈ Finset.Icc 1 N,
        (Finset.univ.filter (fun w => w ∈ binaryHammingBall (reading n) a)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [GrowingTestsSpec.binaryHammingBall, Set.mem_ofPred_eq]
    simp_rw [hammingDist_comm (reading _)]
  change (↑(∑ w : Fin k → ZMod 2,
    ((Finset.Icc 1 N).filter (fun n => reading n ∈ binaryHammingBall w a)).card) : ℝ) /
      (Fintype.card (Fin k → ZMod 2) : ℝ) = _
  rw [swap_counts]
  simp [card_binaryHammingBall, GrowingTestsSpec.binaryHammingBallFraction,
    mul_div_assoc]

end ShiftLimits
