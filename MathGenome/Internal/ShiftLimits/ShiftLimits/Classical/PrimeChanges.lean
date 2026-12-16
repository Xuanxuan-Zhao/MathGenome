import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.PrimeChanges
import MathGenome.Internal.ShiftLimits.ShiftLimits.Classical.Six
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped BigOperators

namespace ShiftLimits.Classical.PrimeChanges

open OrdinaryV89 PrimeChangesSpec
open LocalUniformity (archimedeanTwist primesUpTo mem_primesUpTo)

universe v

theorem inductionBound : inductionBoundStatement :=
  DistanceHeights.inductionBound

theorem primitiveTest : primitiveTestStatement :=
  DistanceHeights.primitiveTest

open private abs_twisted_re_le_one from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights

theorem distanceBound : distanceBoundStatement := by
  classical
  intro b c hb hc S _ hsum hagree q _ χ t X
  let term (f : ArithmeticSequence) (p : ℕ) : ℝ :=
    (1 - (f p * star (characterSequence χ p) * archimedeanTwist (-t) p).re) / (p : ℝ)
  rw [pretentiousDistanceSq_twist, pretentiousDistanceSq_twist]
  change |(∑ p ∈ primesUpTo X, term b p) - ∑ p ∈ primesUpTo X, term c p| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primesUpTo X, |term b p - term c p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primesUpTo X, 2 * S.indicator (fun k : ℕ => (k : ℝ)⁻¹) p := by
      apply sum_le_sum
      intro p hp
      have hprime := ((mem_primesUpTo X p).mp hp).1
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS]
        have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        have hb' := abs_le.mp (abs_twisted_re_le_one χ hb t hprime.pos)
        have hc' := abs_le.mp (abs_twisted_re_le_one χ hc t hprime.pos)
        dsimp only [term]
        rw [← sub_div, abs_div, abs_of_pos hpos, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ hpos.le
        exact abs_le.mpr ⟨by linarith only [hb'.2, hc'.1], by linarith only [hb'.1, hc'.2]⟩
      · simp [Set.indicator_of_notMem hpS, term, hagree p hprime hpS]
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ ?_) (by norm_num)
      intro p _
      rw [Set.indicator_apply]
      split <;> positivity

private theorem aperiodic_of_bounded_distance {b c : ArithmeticSequence} {K : ℝ}
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ),
      |pretentiousDistanceSq b (characterTwist χ t) X -
        pretentiousDistanceSq c (characterTwist χ t) X| ≤ K) (hb : D b) :
    D c := by
  change DAtHeight 1 b at hb
  change DAtHeight 1 c
  rw [dAtHeight_iff_uniform] at hb ⊢
  intro q _ χ M
  filter_upwards [hb q χ (M + K)] with X hX t ht
  have hlarge := hX t ht
  have hupper := (abs_le.mp (h q χ t X)).2
  linarith

theorem sameTests : sameTestsStatement.{v} := by
  intro b c hb hc hbm hcm S hprime hsum hagree
  have hdist := distanceBound b c hb hc S hprime hsum hagree
  have hD : D b ↔ D c :=
    ⟨aperiodic_of_bounded_distance hdist,
      aperiodic_of_bounded_distance (fun q _ χ t X => by
        simpa only [abs_sub_comm] using hdist q χ t X)⟩
  obtain ⟨hUb, hCb, hOb, hMb, hEb⟩ := sixConditions.{v} b hb hbm
  obtain ⟨hUc, hCc, hOc, hMc, hEc⟩ := sixConditions.{v} c hc hcm
  exact ⟨hD, hUb.symm.trans (hD.trans hUc), hCb.symm.trans (hD.trans hCc),
    hOb.symm.trans (hD.trans hOc), hMb.symm.trans (hD.trans hMc),
    hEb.symm.trans (hD.trans hEc)⟩

theorem liouvilleMoebiusSameTests : liouvilleMoebiusSameTestsStatement.{v} := by
  open LocalUniformity.Arith in
  exact sameTests.{v} liouville moebius liouville_one_bounded moebius_one_bounded
    ⟨liouville_one, fun m n hm hn _ => liouville_completely_multiplicative m n hm hn⟩
    OrdinaryV89.moebius_multiplicative ∅ (by simp) (by simp)
    (fun p hp _ => (liouville_prime p hp).trans (moebius_prime p hp).symm)

theorem liouvilleMoebiusDifferOnMultiplesOfFour :
    liouvilleMoebiusDifferOnMultiplesOfFourStatement := by
  intro n hn hdiv
  have hnsq : ¬Squarefree n :=
    fun hsq => Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two hdiv
  rw [moebius_piecewise n hn, ite_eq_right hnsq]
  intro hz
  have hs : liouville n ^ 2 = 1 := LocalUniformity.Arith.liouville_sq n hn
  rw [hz] at hs
  norm_num at hs

theorem liouvilleMoebiusDisagreementDensity :
    liouvilleMoebiusDisagreementDensityStatement := by
  classical
  let count (N : ℕ) := ((Ioc 0 N).filter (fun n => liouville n ≠ moebius n)).card
  change (1 / 4 : ℝ) ≤ liminf (fun N : ℕ => (count N : ℝ) / N) atTop
  have hcount (N : ℕ) : N / 4 ≤ count N := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div N 4]
    apply card_le_card
    intro n hn
    obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, liouvilleMoebiusDifferOnMultiplesOfFour n (mem_Ioc.mp hn).1 hdiv⟩
  have hbounded : ∀ N : ℕ, (count N : ℝ) / N ≤ 1 := by
    intro N
    have hle : count N ≤ N := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using
        (card_filter_le (s := Ioc 0 N) (p := fun n => liouville n ≠ moebius n))
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) zero_le_one (by
      rw [one_mul]
      exact_mod_cast hle)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hbounded)
  have hgap : 0 < 1 / 4 - r := sub_pos.mpr hr
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / (1 / 4 - r))
  filter_upwards [eventually_ge_atTop (max 1 K)] with N hN
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N from lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN))
  have hlarge : 1 ≤ (N : ℝ) * (1 / 4 - r) := by
    apply (div_le_iff₀ hgap).mp
    exact hK.trans (by exact_mod_cast (le_max_right 1 K).trans hN)
  have hfloor : N ≤ 4 * (N / 4) + 3 := by omega
  have hfloor' : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hfloor
  have hc : ((N / 4 : ℕ) : ℝ) ≤ count N := by exact_mod_cast hcount N
  apply (le_div_iff₀ hNpos).mpr
  linarith only [hlarge, hfloor', hc]

end ShiftLimits.Classical.PrimeChanges
