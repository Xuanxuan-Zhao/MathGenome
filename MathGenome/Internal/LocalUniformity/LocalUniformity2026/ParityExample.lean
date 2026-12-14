import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ParityExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.AbelSummation
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset Complex Filter MeasureTheory

namespace LocalUniformity.ParityExample

open ParityExampleSpec ZPeriodic
open private sum_initialSegment from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic

noncomputable section

theorem multiplicative : multiplicativeStatement := by
  constructor
  · intro m n _ _ hcop
    have h : ¬ (Even m ∧ Even n) := by
      rintro ⟨hm, hn⟩
      rw [even_iff_two_dvd] at hm hn
      have h := Nat.dvd_gcd hm hn
      rw [hcop.gcd_eq_one] at h
      omega
    by_cases hm : Even m <;> by_cases hn : Even n <;> simp_all [paritySign, Nat.even_mul, -Nat.not_even_iff_odd]
  · intro n _
    by_cases h : Even n <;> simp [paritySign, h]

private theorem phase_half (n : ℕ) : additivePhase ((n : ℝ) / 2) = (-1 : ℂ) ^ n := by
  unfold additivePhase
  rw [show 2 * Real.pi * ((n : ℝ) / 2) = (n : ℝ) * Real.pi by ring,
    ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul, exp_pi_mul_I]

theorem linearCorrelation : linearCorrelationStatement := by
  have h (n : ℕ) : paritySign n * additivePhase ((n : ℝ) / 2) = -1 := by
    rw [phase_half]
    rcases Nat.even_or_odd n with hn | hn
    · simp [paritySign, hn, hn.neg_one_pow]
    · simp [paritySign, (Nat.not_even_iff_odd.mpr hn), hn.neg_one_pow]
  exact ⟨fun n _ => h n, fun x H _ _ => by simp [h, nsmul_eq_mul]⟩

private theorem paritySign_add_even (n q : ℕ) (hq : Even q) :
    paritySign (n + q) = paritySign n := by
  rcases hq with ⟨k, rfl⟩
  have he : Even (n + (k + k)) ↔ Even n := by
    simp only [Nat.even_iff]
    omega
  simp [paritySign, he]

private theorem paritySign_add_odd (n q : ℕ) (hq : ¬ Even q) :
    paritySign (n + q) = -paritySign n := by
  have he : Even (n + q) ↔ ¬ Even n := by
    simp only [Nat.even_iff] at *
    omega
  by_cases h : Even n <;> simp [paritySign, he, h]

private def coefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  paritySign n * conjugate (characterSequence χ n)

private theorem character_add_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    characterSequence χ (n + q) = characterSequence χ n := by simp [characterSequence]

private theorem character_zero_of_even {q n : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : Even q) (hn : Even n) : characterSequence χ n = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  intro h
  rw [even_iff_two_dvd] at hn hq
  have hg := Nat.dvd_gcd hn hq
  rw [h.gcd_eq_one] at hg
  omega

private theorem coefficient_even_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : Even q) (n : ℕ) : coefficient χ n = conjugate (characterSequence χ n) := by
  by_cases hn : Even n
  · simp [coefficient, conjugate, character_zero_of_even χ hq hn]
  · simp [coefficient, paritySign, hn]

private theorem coefficient_odd_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : ¬ Even q) (n : ℕ) : coefficient χ (n + q) = -coefficient χ n := by
  simp [coefficient, character_add_period, paritySign_add_odd n q hq]

private theorem coefficient_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖coefficient χ n‖ ≤ 1 := by
  have hs : ‖paritySign n‖ = 1 := by
    by_cases h : Even n <;> simp [paritySign, h]
  rw [coefficient, norm_mul, hs, one_mul, conjugate, norm_star]
  exact χ.norm_le_one _

private theorem primitive_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∃ p : ℕ, 0 < p ∧ p ≤ q + q ∧ Function.Periodic (coefficient χ) p ∧
      (∑ n ∈ initialSegment p, coefficient χ n) = 0 := by
  by_cases hq : Even q
  · refine ⟨q, NeZero.pos q, by omega, ?_, ?_⟩
    · intro n
      simp [coefficient_even_period χ hq, character_add_period]
    · have hne : χ ≠ 1 := by
        rintro rfl
        have h := hχ
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
        simp [← h] at hq
      have hz : ∑ n ∈ initialSegment q, characterSequence χ n = 0 := by
        have hm := ZPeriodic.nonprincipalMean χ hne
        exact (div_eq_zero_iff.mp hm).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne q))
      simp_rw [coefficient_even_period χ hq, conjugate]
      change (∑ n ∈ initialSegment q, (starAddEquiv (R := ℂ)) (characterSequence χ n)) = 0
      rw [← map_sum, hz, map_zero]
  · refine ⟨q + q, by have := NeZero.pos q; omega, le_rfl, ?_, ?_⟩
    · intro n
      rw [← Nat.add_assoc, coefficient_odd_shift χ hq, coefficient_odd_shift χ hq, neg_neg]
    · rw [sum_initialSegment, sum_range_add]
      simp_rw [show ∀ j : ℕ, q + j + 1 = (j + 1) + q by omega, coefficient_odd_shift χ hq]
      rw [sum_neg_distrib, add_neg_cancel]

private theorem positivePartial_bound (a : ArithmeticSequence) {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic a p) (hzero : (∑ n ∈ initialSegment p, a n) = 0)
    (ha : ∀ n, ‖a n‖ ≤ 1) (u : ℝ) : ‖partialSum a u‖ ≤ p := by
  let S (m : ℕ) := ∑ n ∈ initialSegment m, a n
  have hS : Function.Periodic S p := by
    intro m
    have he : S (m + p) = S p + S m := by
      simp only [S, sum_initialSegment]
      rw [Nat.add_comm m p, sum_range_add]
      congr 1
      exact sum_congr rfl fun j _ => by
        rw [show p + j + 1 = (j + 1) + p by omega, hper]
    rw [he, show S p = 0 from hzero, zero_add]
  change ‖S ⌊u⌋₊‖ ≤ _
  rw [← hS.map_mod_nat]
  calc
    ‖S (⌊u⌋₊ % p)‖ ≤ ∑ j ∈ range (⌊u⌋₊ % p), ‖a (j + 1)‖ := by
      simp only [S, sum_initialSegment]
      exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (⌊u⌋₊ % p), (1 : ℝ) := sum_le_sum fun j _ => ha (j + 1)
    _ ≤ p := by simpa using (Nat.mod_lt ⌊u⌋₊ hp).le

private theorem partial_bound {Q q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ Q) (u : ℝ) :
    ‖∑ n ∈ Icc 0 ⌊u⌋₊, coefficient χ n‖ ≤ (2 * Q : ℝ) + 1 := by
  obtain ⟨p, hp, hpq, hper, hzero⟩ := primitive_period χ hχ
  have he : Icc 0 ⌊u⌋₊ = insert 0 (initialSegment ⌊u⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert, initialSegment]
    omega
  rw [he, sum_insert (by simp [initialSegment])]
  have hh := positivePartial_bound _ hp hper hzero (coefficient_norm χ) u
  unfold partialSum at hh
  have hle : (p : ℝ) ≤ 2 * Q := by exact_mod_cast (show p ≤ 2 * Q by omega)
  exact (norm_add_le _ _).trans (by linarith [coefficient_norm χ 0])

private def realTwist (τ t : ℝ) : ℂ :=
  exp ((τ : ℂ) * I * (Real.log t : ℂ))

private theorem realTwist_norm (τ t : ℝ) : ‖realTwist τ t‖ = 1 := by
  simp [realTwist, norm_exp, mul_re, mul_im]

private theorem hasDerivAt_realTwist (τ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (realTwist τ) (realTwist τ t * ((τ : ℂ) * I * ↑(t⁻¹ : ℝ))) t := by
  exact (((Real.hasDerivAt_log ht).ofReal_comp).const_mul ((τ : ℂ) * I)).cexp

private theorem sum_twist_bound (a : ArithmeticSequence) {B C X τ : ℝ}
    (hC : |τ| ≤ C) (hX : 1 ≤ X)
    (hpartial : ∀ u : ℝ, ‖∑ n ∈ Icc 0 ⌊u⌋₊, a n‖ ≤ B) :
    ‖∑ n ∈ samples X X, a n * archimedeanTwist τ n‖ ≤ (2 + C) * B := by
  have hx : 0 < X := by linarith
  have hxx : X ≤ X + X := by linarith
  have hd (t : ℝ) (ht : X ≤ t) :=
    hasDerivAt_realTwist τ (hx.trans_le ht).ne'
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc X (X + X)) :
      DifferentiableAt ℝ (realTwist τ) t := (hd t ht.1).differentiableAt
  have hint : IntegrableOn (deriv (realTwist τ)) (Set.Icc X (X + X)) := by
    apply ContinuousOn.integrableOn_Icc
    have hcont : ContinuousOn (realTwist τ) (Set.Icc X (X + X)) :=
      fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    have hinv : ContinuousOn (fun t : ℝ => (↑(t⁻¹) : ℂ)) (Set.Icc X (X + X)) :=
      continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀
        (fun t ht => (hx.trans_le ht.1).ne'))
    apply (hcont.mul (continuousOn_const.mul hinv)).congr
    exact fun t ht => (hd t ht.1).deriv
  have hsum := sum_mul_eq_sub_sub_integral_mul a hx.le hxx hdiff hint
  have hi :
      ‖∫ t in Set.Ioc X (X + X), deriv (realTwist τ) t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n‖ ≤ C * B := by
    rw [← intervalIntegral.integral_of_le hxx]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => deriv (realTwist τ) t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n)
      (C := C * B / X) (a := X) (b := X + X) (by
        intro t ht
        rw [Set.uIoc_of_le hxx] at ht
        have ht' : 0 < t := hx.trans ht.1
        rw [(hd t ht.1.le).deriv, norm_mul, norm_mul, norm_mul, norm_mul, realTwist_norm,
          norm_real, norm_I, norm_real, one_mul, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr ht'.le)]
        have hdiv : |τ| * t⁻¹ ≤ C / X := by
          rw [← div_eq_mul_inv]
          exact (div_le_div_of_nonneg_left (abs_nonneg _) hx ht.1.le).trans
            (div_le_div_of_nonneg_right hC hx.le)
        calc
          |τ| * t⁻¹ * ‖∑ n ∈ Icc 0 ⌊t⌋₊, a n‖ ≤ (C / X) * B :=
            mul_le_mul hdiv (hpartial t) (norm_nonneg _)
              (div_nonneg ((abs_nonneg _).trans hC) hx.le)
          _ = C * B / X := by ring)
    convert h using 1
    rw [show X + X - X = X by ring, abs_of_pos hx]
    field_simp
  unfold samples
  simp_rw [mul_comm (a _), show ∀ n : ℕ, archimedeanTwist τ n = realTwist τ n from fun _ => rfl]
  rw [hsum]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hi)
    |>.trans_eq (show B + B + C * B = (2 + C) * B by ring)
  simp only [norm_mul, realTwist_norm, one_mul]
  exact add_le_add (hpartial _) (hpartial _)

theorem primitiveVanishing : primitiveVanishingStatement := by
  intro Q C _ _ ε hε
  let B : ℝ := 2 * Q + 1
  let K : ℝ := (2 + C) * B
  refine ⟨max 1 (K / ε + 1), le_max_left _ _, ?_⟩
  intro X q _ χ τ hX hχ hq hτ
  have hx : 1 ≤ X := (le_max_left _ _).trans hX
  have hcut : K / ε < X := by linarith [(le_max_right (1 : ℝ) (K / ε + 1)).trans hX]
  have hq' : q ≤ Q := hχ ▸ hq
  have hbound := sum_twist_bound (coefficient χ) (B := B) (τ := -τ) (by simpa using hτ) hx
    (partial_bound χ hχ hq')
  have hx' : 0 < X := by linarith
  unfold dyadicTwist
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx', div_lt_iff₀ hx']
  exact hbound.trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hcut)

private theorem sample_sum_eq_partial_sub (a : ArithmeticSequence) {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ samples X X, a n) = partialSum a (X + X) - partialSum a X := by
  have hlow : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hX)
  have hhigh : ⌊X⌋₊ ≤ ⌊X + X⌋₊ := Nat.floor_le_floor (by linarith)
  have hd : initialSegment ⌊X + X⌋₊ \ initialSegment ⌊X⌋₊ = samples X X := by
    apply Finset.ext
    intro n
    simp only [Finset.mem_sdiff, initialSegment, samples, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsub : initialSegment ⌊X⌋₊ ⊆ initialSegment ⌊X + X⌋₊ :=
    fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hhigh⟩
  have h := sum_sdiff hsub (f := a)
  rw [hd] at h
  unfold partialSum
  exact eq_sub_of_add_eq h

theorem principalDetection : principalDetectionStatement := by
  constructor
  · simp [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  let χ : DirichletCharacter ℂ 2 := 1
  let a := characterSequence χ
  have hmean : periodMean a 2 = (1 / 2 : ℂ) := by
    have ha1 : a 1 = 1 := by simp [a, χ, characterSequence, MulChar.one_apply]
    have ha2 : a 2 = 0 := character_zero_of_even χ (by decide) (by decide)
    rw [periodMean, sum_initialSegment]
    norm_num [sum_range_succ, ha1, ha2]
  have hperiod : PositivePeriodic a 2 := fun n _ => character_add_period χ n
  obtain ⟨D, _hD, hrem⟩ := ZPeriodic.boundedRemainder a 2 (by decide) hperiod
  have hcoef (n : ℕ) : coefficient χ n = a n := by
    rw [coefficient_even_period χ (by decide)]
    change conjugate (a n) = a n
    by_cases hn : Even n
    · rw [show a n = 0 from character_zero_of_even χ (by decide) hn]
      simp [conjugate]
    · have hu : IsUnit (n : ZMod 2) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hn))
      rw [show a n = 1 from MulChar.one_apply hu]
      simp [conjugate]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((D + D) / ε + 1), ?_⟩
  intro X hX
  have hx : 1 ≤ X := (le_max_left _ _).trans hX
  have hx' : 0 < X := by linarith
  have hcut : (D + D) / ε < X := by
    linarith [(le_max_right (1 : ℝ) ((D + D) / ε + 1)).trans hX]
  have hid :
      dyadicTwist χ X 0 - (1 / 2 : ℂ) = (remainder a 2 (X + X) - remainder a 2 X) / ↑X := by
    unfold dyadicTwist
    simp only [neg_zero, archimedeanTwist, ofReal_zero, zero_mul, exp_zero, mul_one]
    change (∑ n ∈ samples X X, coefficient χ n) / (X : ℂ) - 1 / 2 = _
    simp_rw [hcoef]
    rw [sample_sum_eq_partial_sub a hx, remainder, remainder, hmean, ofReal_add]
    have hxc : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx'.ne'
    field_simp
    ring
  change dist (dyadicTwist χ X 0) (1 / 2 : ℂ) < ε
  rw [dist_eq_norm, hid, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx', div_lt_iff₀ hx']
  exact ((norm_sub_le _ _).trans (add_le_add (hrem _ (by linarith)) (hrem _ hx))).trans_lt
    (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hcut)

theorem eulerFactor : eulerFactorStatement := by
  let a : ℕ → ℂ := fun b => paritySign (2 ^ b) / (2 : ℂ) ^ b
  have htail (b : ℕ) : a (b + 1) = -(1 / (2 : ℂ)) * (1 / (2 : ℂ)) ^ b := by
    simp [a, paritySign, pow_succ, div_eq_mul_inv, mul_comm]
  have hn : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]
  have hs : Summable (fun b : ℕ => a (b + 1)) := by
    simp_rw [htail]
    exact (summable_geometric_of_norm_lt_one hn).mul_left _
  have hsum := (summable_nat_add_iff 1).mp hs
  change Summable a ∧ (1 - 1 / (2 : ℂ)) * ∑' b, a b = 0
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, show a 0 = 1 by simp [a, paritySign, Nat.even_iff]]
  simp_rw [htail]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hn]
  norm_num

end
end LocalUniformity.ParityExample
