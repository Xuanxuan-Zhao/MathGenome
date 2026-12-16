import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.WordAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeRaise
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm

open OrdinaryV89
open LocalUniformity (finiteAverage)
open Finset
open scoped BigOperators

namespace ShiftLimits.Mixing.WordAverage

private theorem expect_block (m : ℕ) (v : IntegerSequence) :
    (𝔼 i ∈ range m, v (i : ℤ)) = 𝔼 i ∈ (blockInterval m).integers, v i := by
  have hblock : (blockInterval m).integers = Ico (0 : ℤ) (m : ℤ) := by
    simpa [AffineCubeTransferSpec.translatedBlock, blockInterval] using
      AffineCubeTransfer.translatedBlockIntegers 0 m
  rw [hblock]
  apply expect_nbij (fun i : ℕ => (i : ℤ))
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ico, Int.natCast_nonneg, true_and]
    exact_mod_cast hi
  · intros
    rfl
  · intro i _ j _ hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij
  · intro i hi
    simp only [coe_Ico, Set.mem_Ico] at hi
    exact ⟨i.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hi.1⟩

theorem wordMeanBound : WordAverageSpec.wordMeanBound := by
  intro s hs
  obtain ⟨C, hC, hraise⟩ := AffineCubeRaise.intervalGowersRaise s (by omega)
  refine ⟨C, hC, ?_⟩
  intro m hm v
  have h := hraise 0 v hm (r := 1) (by omega) (by omega)
  have hblock : AffineCubeTransferSpec.translatedBlock 0 m = blockInterval m := by
    simp [AffineCubeTransferSpec.translatedBlock, blockInterval]
  rw [hblock, AffineCubeNorm.intervalFirstOrder] at h
  rw [finiteAverage, expect_block]
  exact h

/-- The shift exchanges a prefix for a tail of the same length. The formula
holds even when the two length-`n` intervals are disjoint. -/
private theorem shiftMeanBound {g : ℕ → ℂ} {n m j : ℕ} {B : ℝ}
    (hn : 0 < n) (hj : j < m) (hB : 0 ≤ B)
    (hg : ∀ k ∈ range (n + m - 1), ‖g k‖ ≤ B) :
    ‖(𝔼 i ∈ range n, g i) - (𝔼 i ∈ range n, g (i + j))‖ ≤
      (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B := by
  have hsplit :
      (∑ i ∈ range n, g i) - (∑ i ∈ range n, g (i + j)) =
        (∑ i ∈ range j, g i) - (∑ i ∈ range j, g (i + n)) := by
    have hnj := sum_range_add g n j
    have hjn := sum_range_add g j n
    rw [Nat.add_comm j n] at hjn
    have hcomm (r t : ℕ) :
        (∑ i ∈ range r, g (i + t)) = ∑ i ∈ range r, g (t + i) :=
      sum_congr rfl fun i _ => congrArg g (Nat.add_comm i t)
    rw [hcomm n j, hcomm j n]
    linear_combination hjn - hnj
  have hsum (t : ℕ) (ht : t = 0 ∨ t = n) :
      ‖∑ i ∈ range j, g (i + t)‖ ≤ (j : ℝ) * B := by
    calc
      _ ≤ ∑ i ∈ range j, ‖g (i + t)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range j, B := by
        refine sum_le_sum fun i hi => hg _ (mem_range.mpr ?_)
        have hi' := mem_range.mp hi
        rcases ht with rfl | rfl <;> omega
      _ = _ := by simp
  have hj' : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ m - 1 by omega)
  simp only [expect_eq_sum_div_card, card_range, ← sub_div, hsplit, norm_div,
    Complex.norm_natCast]
  calc
    _ ≤ ((j : ℝ) * B + (j : ℝ) * B) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ‖∑ i ∈ range j, g i‖ + ‖∑ i ∈ range j, g (i + n)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (by simpa using hsum 0 (Or.inl rfl)) (hsum n (Or.inr rfl))
    _ ≤ (2 * ((m - 1 : ℕ) : ℝ) * B) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hj' hB]
    _ = _ := by ring

theorem intervalMeanBound : WordAverageSpec.intervalMeanBound := by
  intro s hs
  obtain ⟨C, hC, hword⟩ := wordMeanBound s hs
  refine ⟨C, hC, ?_⟩
  intro a n m hn hm f B hB hf
  let g (i : ℕ) := f (a + (i : ℤ))
  let U : ℂ := 𝔼 i ∈ range n, g i
  let W (i : ℕ) : ℂ := 𝔼 j ∈ range m, g (i + j)
  let V : ℂ := 𝔼 i ∈ range n, W i
  let E : ℝ := (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B
  have hmne : (range m).Nonempty := nonempty_range_iff.mpr hm.ne'
  have herr : ‖U - V‖ ≤ E := by
    have heq : U - V = 𝔼 j ∈ range m, (U - 𝔼 i ∈ range n, g (i + j)) := by
      rw [expect_sub_distrib, expect_const hmne]
      congr 1
      exact expect_comm _ _ _
    rw [heq]
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    rw [← expect_const hmne E]
    exact expect_le_expect fun j hj => shiftMeanBound hn (mem_range.mp hj) hB hf
  have hW (i : ℕ) : ‖W i‖ ≤ C * blockGowers s m (fun j => f (a + (i : ℤ) + j)) := by
    simpa [W, g, finiteAverage, Nat.cast_add, add_assoc] using
      hword m hm (fun j => f (a + (i : ℤ) + j))
  change ‖U‖ ≤ C * (𝔼 i ∈ range n, blockGowers s m (fun j => f (a + (i : ℤ) + j))) + E
  calc
    ‖U‖ ≤ ‖V‖ + ‖U - V‖ := norm_le_insert' _ _
    _ ≤ (𝔼 i ∈ range n, ‖W i‖) + E := add_le_add (RCLike.norm_expect_le (K := ℂ)) herr
    _ ≤ _ := by
      rw [mul_expect]
      exact add_le_add_left (expect_le_expect fun i _ => hW i) E

end ShiftLimits.Mixing.WordAverage
