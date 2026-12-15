import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.DistanceHeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Real DirichletCharacter
open scoped BigOperators

namespace OrdinaryV89.DistanceHeights

open DistanceHeightsSpec
open LocalUniformity (archimedeanTwist primesUpTo mem_primesUpTo)

private theorem abs_twisted_re_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {b : ArithmeticSequence} (hb : OneBounded b)
    (t : ℝ) {p : ℕ} (hp : 0 < p) :
    |(b p * star (characterSequence χ p) * archimedeanTwist (-t) p).re| ≤ 1 := by
  have hphase : ‖archimedeanTwist (-t) p‖ = 1 := by
    unfold archimedeanTwist
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, hphase, mul_one]
  have hχ : ‖star (characterSequence χ p)‖ ≤ 1 := by
    rw [norm_star]
    exact χ.norm_le_one _
  exact (mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg _)).trans (by simpa using hχ)

theorem inductionBound : inductionBoundStatement := by
  classical
  intro d q _ _ h χ b hb t X
  let summand := fun {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (p : ℕ) =>
    (1 - (b p * star (characterSequence ψ p) * archimedeanTwist (-t) p).re) / (p : ℝ)
  rw [pretentiousDistanceSq_twist, pretentiousDistanceSq_twist]
  change |(∑ p ∈ primesUpTo X, summand (changeLevel h χ) p) -
    (∑ p ∈ primesUpTo X, summand χ p)| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primesUpTo X, |summand (changeLevel h χ) p - summand χ p| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (primesUpTo X).filter (fun p => p ∣ q), (p : ℝ)⁻¹ := by
      rw [sum_filter]
      apply sum_le_sum
      intro p hp
      have hprime := ((mem_primesUpTo X p).mp hp).1
      have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hind := ApConductor.induction h χ (p : ℤ)
      by_cases hdiv : p ∣ q
      · have hnc : ¬ IsCoprime (p : ℤ) (q : ℤ) :=
          fun hc => (hprime.coprime_iff_not_dvd.mp hc.natCoprime) hdiv
        have hz : characterSequence (changeLevel h χ) p = 0 := by
          simpa only [LocalUniformity.characterSequence, Int.cast_natCast] using hind.2.2 hnc
        simp only [hdiv, ite_true, summand, hz, star_zero, mul_zero, zero_mul, Complex.zero_re,
          sub_zero, ← sub_div, sub_sub_cancel, abs_div, abs_of_pos hp', ← one_div]
        exact div_le_div_of_nonneg_right (abs_twisted_re_le_one χ hb t hprime.pos) hp'.le
      · have hc := ((hprime.coprime_iff_not_dvd).mpr hdiv).isCoprime
        have heq : characterSequence (changeLevel h χ) p = characterSequence χ p := by
          simpa only [LocalUniformity.characterSequence, Int.cast_natCast] using hind.2.1 hc
        simp [summand, hdiv, heq]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hdiv⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr
          ⟨((mem_primesUpTo X p).mp hp).1, hdiv, NeZero.ne q⟩
      · intro p _ _
        positivity

theorem primitiveTest : primitiveTestStatement := by
  intro b hb
  constructor
  · intro h q _ χ _
    exact h q χ
  · intro h
    apply (dAtHeight_iff_uniform 1 b).mpr
    intro q _ χ M
    obtain ⟨hne, hprim, hind, _⟩ := ApConductor.primitiveInducing q χ
    let : NeZero χ.conductor := ⟨hne⟩
    let C : ℝ := ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      tendsto_atTop.mp (h χ.conductor χ.primitiveCharacter hprim) (M + C)] with X hX hmin t ht
    have hlarge := hmin.trans ((minimumDistanceSq_attained b χ.primitiveCharacter 1 X hX).2
      ⟨t, (mem_frequencyBox 1 X t).mpr ht, rfl⟩)
    have hbound := inductionBound χ.conductor_dvd_level χ.primitiveCharacter b hb t X
    rw [hind] at hbound
    have hlower := (abs_le.mp hbound).1
    change -C ≤ _ at hlower
    linarith

theorem cutoffIncrement : cutoffIncrementStatement := by
  obtain ⟨C, hC, hinterval⟩ := PrimeCounts.reciprocalPrimeInterval
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ b hb A X t hA hX
  dsimp only
  have hpos : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hXY : X ≤ X ^ A := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) hA
  have hsub : primesUpTo X ⊆ primesUpTo (X ^ A) := by
    intro p hp
    obtain ⟨hp, hpx⟩ := (mem_primesUpTo X p).mp hp
    exact (mem_primesUpTo (X ^ A) p).mpr ⟨hp, hpx.trans hXY⟩
  rw [pretentiousDistanceSq_twist, pretentiousDistanceSq_twist, ← sum_sdiff hsub, add_sub_cancel_right]
  constructor
  · apply sum_nonneg
    intro p hp
    have hprime := ((mem_primesUpTo (X ^ A) p).mp (mem_sdiff.mp hp).1).1
    exact div_nonneg (sub_nonneg.mpr
      ((le_abs_self _).trans (abs_twisted_re_le_one χ hb t hprime.pos))) (by positivity)
  · have hsum := (abs_le.mp (hinterval X (X ^ A) hX hXY)).2
    rw [log_rpow hpos, mul_div_cancel_right₀ _ hlog.ne'] at hsum
    calc
      _ ≤ ∑ p ∈ primesUpTo (X ^ A) \ primesUpTo X, 2 * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hprime := ((mem_primesUpTo (X ^ A) p).mp (mem_sdiff.mp hp).1).1
        have hre := (abs_le.mp (abs_twisted_re_le_one χ hb t hprime.pos)).1
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (∑ p ∈ primesUpTo (X ^ A) \ primesUpTo X, (p : ℝ)⁻¹) := by
        rw [mul_sum]
      _ ≤ _ := by
        rw [show 2 * C / log X = 2 * (C / log X) by ring]
        linarith only [hsum]

theorem heightInvariant : heightInvariantStatement := by
  intro b hb A hA
  change DAtHeight 1 b ↔ DAtHeight A b
  rw [dAtHeight_iff_uniform 1 b, dAtHeight_iff_uniform A b]
  constructor
  · intro h q _ χ M
    obtain ⟨C, hC, hcut⟩ := cutoffIncrement
    have hpow : Tendsto (fun X : ℝ => X ^ A) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    filter_upwards [eventually_ge_atTop (3 : ℝ), tendsto_log_atTop.eventually
      (eventually_ge_atTop 1), hpow.eventually (h q χ (M + (2 * log A + C)))] with X hX hlog hlarge
    intro t ht
    have hlarge' := hlarge t (by simpa only [rpow_one] using ht)
    have hC' : C / log X ≤ C := by
      simpa only [div_one] using div_le_div_of_nonneg_left hC (by norm_num) hlog
    have hinc := (hcut χ b hb A X t hA hX).2
    linarith
  · intro h q _ χ M
    filter_upwards [eventually_ge_atTop (1 : ℝ), h q χ M] with X hX hlarge t ht
    apply hlarge t
    rw [rpow_one] at ht
    exact ht.trans (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hX hA)

end OrdinaryV89.DistanceHeights
