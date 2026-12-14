import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonIntegral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LocalUniformity.CommonIntegral

open CommonIntegralSpec LongConvolutionSpec PerronSpec
open ArithmeticFunction Set MeasureTheory intervalIntegral
open scoped BigOperators
local infixl:70 " ⍟ " => LSeries.convolution

noncomputable section

open private summable_amplitudes weight_nonneg weight_le_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron

open private mem_positiveUpTo regroup_pairs onLine_re rough_norm_le unitSequence unit_bounded
  unit_multiplicative roughMultiplicative roughOneBounded zeta_near_one integral_log_power
  integral_decaying_power from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution

private theorem sum_convolution {R : Type*} [Semiring R] (a b : ℕ → R) (z : ℝ) :
    (∑ n ∈ positiveUpTo z, (a ⍟ b) n) =
      ∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m), a m * b n := by
  rw [regroup_pairs, LSeries.convolution_def]
  exact Finset.sum_congr rfl fun n _ => Nat.sum_divisorsAntidiagonal (fun m k => a m * b k)

private theorem sum_convolution_left {R : Type*} [Semiring R] (a b : ℕ → R) (z : ℝ) :
    (∑ n ∈ positiveUpTo z, (a ⍟ b) n) =
      ∑ m ∈ positiveUpTo z, a m * ∑ n ∈ positiveUpTo (z / m), b n := by
  simp only [sum_convolution, Finset.mul_sum]

/-- Both Mangoldt indices lie below X/y whenever their product contributes to the
finite sum. This makes the same two polynomials valid at either cutoff. -/
private theorem sum_coefficients (f : ArithmeticSequence) (X y z α u : ℝ) (hz : z ≤ X) (hy : 0 < y) :
    (∑ j ∈ positiveUpTo z, coefficients f X y α u j) =
      weightedQuadruples f y z α (2 * u) := by
  unfold coefficients weightedQuadruples
  simp only [sum_convolution_left, Finset.mul_sum, div_div]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hm0, _⟩ := mem_positiveUpTo.mp hm
  obtain ⟨hk0, hkz⟩ := mem_positiveUpTo.mp hk
  obtain ⟨hl0, hlz⟩ := mem_positiveUpTo.mp hl
  obtain ⟨hn0, _⟩ := mem_positiveUpTo.mp hn
  have hmk : (k : ℝ) * m ≤ z := (le_div_iff₀ (by positivity)).mp hkz
  have hmkl : (l : ℝ) * (m * k) ≤ z := (le_div_iff₀ (by positivity)).mp hlz
  have lower {j : ℕ} (h : roughMangoldt f y j ≠ 0) : y < (j : ℝ) := by
    unfold roughMangoldt EulerSpec.mangoldtTwist at h
    have hΛ : vonMangoldt j ≠ 0 := by
      intro he
      exact h (by simp [he])
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff j).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hrough : ∀ q ∈ (p ^ e).primeFactors, y < (q : ℝ) := by
      by_contra! h'
      obtain ⟨q, hq, hq'⟩ := h'
      have he : ¬ ((p ^ e : ℕ) ≠ 0 ∧ ∀ q ∈ (p ^ e).primeFactors, y < (q : ℝ)) :=
        fun hr => (not_lt_of_ge hq') (hr.2 q hq)
      exact h (by rw [roughPart, ite_eq_right he, zero_mul])
    have hpos : p ≤ p ^ e := Nat.le_self_pow he.ne' p
    have hp' : p ∈ (p ^ e).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, dvd_pow_self p he.ne', (pow_ne_zero _ hp.ne_zero)⟩
    exact (hrough _ hp').trans_le (by exact_mod_cast hpos)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
  by_cases hk' : roughMangoldt f y k = 0
  · simp [shift, polynomialCoefficients, hk']
  by_cases hl' : roughMangoldt f y l = 0
  · simp [shift, polynomialCoefficients, hl']
  have hkl : (k : ℝ) * l ≤ X := by
    calc
      _ ≤ (l : ℝ) * (m * k) := by nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show 0 ≤ (l : ℝ) * k by positivity)]
      _ ≤ z := hmkl
      _ ≤ X := hz
  have hky := lower hk'
  have hly := lower hl'
  have hyX : 0 < X := (show 0 < (k : ℝ) * l by positivity).trans_le hkl
  have hkX : (k : ℝ) < X / y :=
    (lt_div_iff₀ hy).2 ((mul_lt_mul_of_pos_left hly (by positivity)).trans_le hkl)
  have hlX : (l : ℝ) < X / y :=
    (lt_div_iff₀ hy).2 ((mul_lt_mul_of_pos_left hky (by positivity)).trans_le (by rwa [mul_comm]))
  have hkmem : k ∈ (positiveUpTo (X / y)).filter
      (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y) :=
    Finset.mem_filter.mpr ⟨mem_positiveUpTo.mpr ⟨hk0, hkX.le⟩, hky, hkX⟩
  have hlmem : l ∈ (positiveUpTo (X / y)).filter
      (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y) :=
    Finset.mem_filter.mpr ⟨mem_positiveUpTo.mpr ⟨hl0, hlX.le⟩, hly, hlX⟩
  simp only [shift, polynomialCoefficients, ite_eq_left hkmem, ite_eq_left hlmem]
  have hr (a : ℝ) (ha : 0 < a) :
      a ^ (-(α + 2 * u)) = a ^ (-α) * a ^ (-(2 * u)) := by
    rw [neg_add, Real.rpow_add ha]
  rw [hr (l : ℝ) (by positivity), hr (n : ℝ) (by positivity)]
  rw [Real.mul_rpow (by positivity : 0 ≤ (k : ℝ) * l) (by positivity : 0 ≤ (n : ℝ)),
    Real.mul_rpow (by positivity : 0 ≤ (k : ℝ)) (by positivity : 0 ≤ (l : ℝ)),
    Real.mul_rpow (by positivity : 0 ≤ (l : ℝ)) (by positivity : 0 ≤ (n : ℝ))]
  push_cast
  ring

private theorem term_shift (a : ArithmeticSequence) (r : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (shift a r) s n = LSeries.term a (s + (r : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hcast : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, shift, Complex.ofReal_cpow
    (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.cpow_add _ _ hcast, Complex.cpow_neg]
  ring

private theorem summable_polynomial (f : ArithmeticSequence) (X y : ℝ) (s : ℂ) :
    LSeriesSummable (polynomialCoefficients f X y) s := by
  apply summable_of_ne_finset_zero (s :=
    (positiveUpTo (X / y)).filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y))
  intro n hn
  simp [LSeries.term, polynomialCoefficients, hn]

private theorem series_polynomial (f : ArithmeticSequence) (X y : ℝ) (s : ℂ) :
    LSeries (polynomialCoefficients f X y) s = roughPolynomial f X y s := by
  unfold LSeries roughPolynomial
  rw [tsum_eq_sum (s := (positiveUpTo (X / y)).filter
    (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 := (mem_positiveUpTo.mp (Finset.mem_filter.mp hn).1).1.ne'
    rw [LSeries.term_of_ne_zero hn0, polynomialCoefficients, ite_eq_left hn,
      Complex.cpow_neg, div_eq_mul_inv]
  · intro n hn
    simp [LSeries.term, polynomialCoefficients, hn]

private theorem series_coefficients (f : ArithmeticSequence) (X y α u : ℝ) (s : ℂ)
    (hS : LSeriesSummable (smoothPart f y) s)
    (hR : LSeriesSummable (roughPart f y) (s + ((α + 2 * u : ℝ) : ℂ))) :
    LSeriesSummable (coefficients f X y α u) s ∧
    LSeries (coefficients f X y α u) s =
      smoothSeries f y s * roughSeries f y (s + ((α + 2 * u : ℝ) : ℂ)) *
        roughPolynomial f X y (s + (α : ℂ)) *
        roughPolynomial f X y (s + ((α + 2 * u : ℝ) : ℂ)) := by
  let a := polynomialCoefficients f X y
  have sa (r : ℝ) : LSeriesSummable (shift a r) s := by
    show Summable (fun n => LSeries.term (shift a r) s n)
    simp only [term_shift]
    exact summable_polynomial f X y (s + (r : ℂ))
  have sr : LSeriesSummable (shift (roughPart f y) (α + 2 * u)) s := by
    show Summable (fun n => LSeries.term (shift (roughPart f y) (α + 2 * u)) s n)
    simp only [term_shift]
    exact hR
  have htail := (sa (α + 2 * u)).convolution sr
  refine ⟨hS.convolution ((sa α).convolution htail), ?_⟩
  unfold coefficients
  change LSeries (smoothPart f y ⍟ (shift a α ⍟
    (shift a (α + 2 * u) ⍟ shift (roughPart f y) (α + 2 * u)))) s = _
  rw [LSeries_convolution' hS ((sa α).convolution htail),
    LSeries_convolution' (sa α) htail, LSeries_convolution' (sa (α + 2 * u)) sr]
  simp only [LSeries, term_shift] at *
  change smoothSeries f y s * (LSeries a (s + (α : ℂ)) *
    (LSeries a (s + ((α + 2 * u : ℝ) : ℂ)) *
      roughSeries f y (s + ((α + 2 * u : ℝ) : ℂ)))) = _
  simp only [a, series_polynomial]
  ring

private theorem perronSeries_eq (a : ArithmeticSequence) (s : ℂ) (h : LSeriesSummable a s) :
    PerronSpec.dirichletSeries a s = LSeries a s := by
  have hterm (n : ℕ) : a (n + 1) * positivePower (n + 1 : ℝ) (-s) =
      LSeries.term a s (n + 1) := by
    have hn : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have he : a (n + 1) * positivePower (↑(n + 1 : ℕ) : ℝ) (-s) =
        LSeries.term a s (n + 1) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), positivePower,
        Complex.cpow_def_of_ne_zero hn, div_eq_mul_inv, ← Complex.exp_neg, Complex.natCast_log]
      congr 2
      ring
    simpa only [Nat.cast_add, Nat.cast_one] using he
  simp only [PerronSpec.dirichletSeries, hterm, LSeries]
  rw [h.tsum_eq_zero_add]
  simp

private theorem perronConverges (a : ArithmeticSequence) (σ : ℝ)
    (h : LSeriesSummable a (σ : ℂ)) : absolutelyConvergent a σ := by
  unfold absolutelyConvergent
  have hs := (summable_nat_add_iff 1).2 h.norm
  convert hs using 1
  ext n
  have hn : 0 < n + 1 := Nat.succ_pos n
  rw [LSeries.norm_term_eq, ite_eq_right hn.ne', Complex.ofReal_re,
    Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), div_eq_mul_inv]
  push_cast
  rfl

private theorem integrate_coefficients (f : ArithmeticSequence) (X y z : ℝ)
    (hz : z ≤ X) (hy : 0 < y) :
    (2 : ℝ) • (∫ α in (0 : ℝ)..shiftLimit y, ∫ u in (0 : ℝ)..shiftLimit y,
      ∑ j ∈ positiveUpTo z, coefficients f X y α u j) = commonIntegral f y z := by
  simp_rw [sum_coefficients f X y z _ _ hz hy]
  rw [← intervalIntegral.integral_smul]
  simp only [intervalIntegral.smul_integral_comp_mul_left, mul_zero, commonIntegral]

private theorem verticalTerm_eq (f : ArithmeticSequence) (X y z α u : ℝ)
    (hS : ∀ t : ℝ, LSeriesSummable (smoothPart f y) (onLine (integrationLine X - α - u) t))
    (hR : ∀ t : ℝ, LSeriesSummable (roughPart f y) (onLine (integrationLine X + u) t)) :
    verticalTerm (coefficients f X y α u) (integrationLine X - α - u) (truncationHeight X) z =
      (∫ t in -(truncationHeight X)..truncationHeight X,
        let s := onLine (integrationLine X) t
        let q := s - (α : ℂ) - (u : ℂ)
        smoothSeries f y q * roughSeries f y (s + (u : ℂ)) *
          roughPolynomial f X y (s - (u : ℂ)) * roughPolynomial f X y (s + (u : ℂ)) *
          positivePower z q / q) / (↑(2 * Real.pi) : ℂ) := by
  unfold verticalTerm
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  let c := integrationLine X
  have he : linePoint (c - α - u) t = onLine c t - (α : ℂ) - (u : ℂ) := by
    unfold linePoint onLine
    push_cast
    ring
  have ha : linePoint (c - α - u) t + (α : ℂ) = onLine c t - (u : ℂ) := by
    rw [he]
    ring
  have hb : linePoint (c - α - u) t + ((α + 2 * u : ℝ) : ℂ) = onLine c t + (u : ℂ) := by
    rw [he]
    push_cast
    ring
  have hs : LSeriesSummable (smoothPart f y) (linePoint (c - α - u) t) := hS t
  obtain ⟨hconv, hprod⟩ := series_coefficients f X y α u (linePoint (c - α - u) t) hs
    (by
      rw [hb, show onLine c t + (u : ℂ) = onLine (c + u) t by
        unfold onLine
        push_cast
        ring]
      exact hR t)
  change _ * _ / linePoint (c - α - u) t = _
  rw [perronSeries_eq _ _ hconv, hprod, ha, hb, he]

private theorem norm_convolution_le {f g F G : ArithmeticSequence}
    (hF : ∀ n, ‖f n‖ ≤ (F n).re) (hG : ∀ n, ‖g n‖ ≤ (G n).re)
    (hrF : ∀ n, (F n).im = 0) (hrG : ∀ n, (G n).im = 0) :
    (∀ n, ‖(f ⍟ g) n‖ ≤ ((F ⍟ G) n).re) ∧ (∀ n, ((F ⍟ G) n).im = 0) := by
  simp only [LSeries.convolution_def]
  constructor
  · intro n
    rw [Complex.re_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, Complex.mul_re, hrF, hrG, zero_mul, sub_zero]
    exact mul_le_mul (hF _) (hG _) (norm_nonneg _) ((norm_nonneg _).trans (hF _))
  · intro n
    simp [Complex.im_sum, Complex.mul_im, hrF, hrG]

private theorem norm_shift_le {f F : ArithmeticSequence}
    (hF : ∀ n, ‖f n‖ ≤ (F n).re) (hrF : ∀ n, (F n).im = 0) (r : ℝ) :
    (∀ n, ‖shift f r n‖ ≤ (shift F r n).re) ∧ (∀ n, (shift F r n).im = 0) := by
  constructor
  · intro n
    simp only [shift, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hF _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro n
    simp [shift, Complex.mul_im, hrF]

private theorem coefficients_majorized (f : ArithmeticSequence) (hf : OneBounded f)
    (X y α u : ℝ) :
    (∀ n, ‖coefficients f X y α u n‖ ≤ (coefficients unitSequence X y α u n).re) ∧
    (∀ n, (coefficients unitSequence X y α u n).im = 0) := by
  have smooth (n : ℕ) :
      ‖smoothPart f y n‖ ≤ (smoothPart unitSequence y n).re := by
    by_cases h : n ∈ Nat.factoredNumbers (primesUpTo y)
    · have hn := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp h
      simpa [smoothPart, h, unitSequence] using hf n (Nat.pos_of_ne_zero hn.1)
    · simp [smoothPart, h]
  have smoothReal (n : ℕ) : (smoothPart unitSequence y n).im = 0 := by
    unfold smoothPart
    split <;> simp [unitSequence]
  have rough (n : ℕ) :
      ‖roughPart f y n‖ ≤ (roughPart unitSequence y n).re := by
    unfold roughPart
    split
    next h => simpa [unitSequence] using hf n (Nat.pos_of_ne_zero h.1)
    next => simp
  have roughReal (n : ℕ) : (roughPart unitSequence y n).im = 0 := by
    unfold roughPart
    split <;> simp [unitSequence]
  have pol (n : ℕ) :
      ‖polynomialCoefficients f X y n‖ ≤ (polynomialCoefficients unitSequence X y n).re := by
    unfold polynomialCoefficients
    split
    next =>
      simp only [roughMangoldt, EulerSpec.mangoldtTwist, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right (rough n) vonMangoldt_nonneg
    next => simp
  have polReal (n : ℕ) : (polynomialCoefficients unitSequence X y n).im = 0 := by
    unfold polynomialCoefficients
    split <;> simp [roughMangoldt, EulerSpec.mangoldtTwist, Complex.mul_im, roughReal]
  obtain ⟨h₁, h₁'⟩ := norm_shift_le pol polReal α
  obtain ⟨h₂, h₂'⟩ := norm_shift_le pol polReal (α + 2 * u)
  obtain ⟨h₃, h₃'⟩ := norm_shift_le rough roughReal (α + 2 * u)
  obtain ⟨h₄, h₄'⟩ := norm_convolution_le h₂ h₃ h₂' h₃'
  obtain ⟨h₅, h₅'⟩ := norm_convolution_le h₁ h₄ h₁' h₄'
  exact norm_convolution_le smooth h₅ smoothReal h₅'

private theorem errorSum_split (f : ArithmeticSequence) (X y z α u : ℝ)
    (hz : 0 < z) (hT : 0 ≤ truncationHeight X)
    (h : absolutelyConvergent (coefficients f X y α u) (integrationLine X - α - u)) :
    errorSum (coefficients f X y α u) (integrationLine X - α - u) (truncationHeight X) z =
    (∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = true then
      errorTerm f X y z α u n else 0) +
    (∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = false then
      errorTerm f X y z α u n else 0) := by
  let a := errorTerm f X y z α u
  have hs : Summable a := by
    apply (summable_amplitudes hz h).of_nonneg_of_le
    · intro n
      exact mul_nonneg (by positivity : 0 ≤ ‖_‖ * _)
        (weight_nonneg hT _)
    · intro n
      exact mul_le_of_le_one_right (by positivity)
        (weight_le_one _ _)
  have ha (n : ℕ) : 0 ≤ a n := by
    unfold a errorTerm
    exact mul_nonneg (by positivity) (weight_nonneg hT _)
  have hseg (b : Bool) :
      Summable (fun n : ℕ => if decide (n + 1 ∈ comparableIntegers z) = b then a n else 0) :=
    hs.of_nonneg_of_le
      (fun n => by split <;> first | exact ha n | exact le_rfl)
      (fun n => by split <;> first | exact le_rfl | exact ha n)
  change (∑' n, a n) = _
  rw [← (hseg true).tsum_add (hseg false)]
  congr 1
  funext n
  by_cases hn : n + 1 ∈ comparableIntegers z <;> simp [hn, a]

private theorem norm_polynomial_le (f : ArithmeticSequence) (hf : OneBounded f)
    (X y : ℝ) (s : ℂ) :
    ‖roughPolynomial f X y s‖ ≤
      ∑ n ∈ Finset.Ioc 0 ⌊X / y⌋₊, vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  unfold roughPolynomial
  refine le_trans (norm_sum_le _ _) (le_trans
    (b := ∑ n ∈ (positiveUpTo (X / y)).filter
      (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y),
      vonMangoldt n * (n : ℝ) ^ (-s.re)) ?_ ?_)
  · apply Finset.sum_le_sum
    intro n hn
    have hn0 := (mem_positiveUpTo.mp (Finset.mem_filter.mp hn).1).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0, Complex.neg_re,
      roughMangoldt, EulerSpec.mangoldtTwist, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact mul_le_of_le_one_left vonMangoldt_nonneg (by
      unfold roughPart
      split
      · exact hf n hn0
      · simp)
  · have hsub : positiveUpTo (X / y) ⊆ Finset.Ioc 0 ⌊X / y⌋₊ := by
      intro n hn
      exact Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hn)
    exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hsub)
      (fun n _ _ => mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem polynomial_bounds (h : OrdinarySpec.weightedMangoldtStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticSequence), OneBounded f →
      ∀ X y d u : ℝ, 1 ≤ X / y → 0 < d → 0 ≤ u → d + u ≤ 1 / 2 →
        ‖roughPolynomial f X y (onLine (1 + d - u) 0)‖ ≤
          3 * C * (X / y) ^ u * (d + u)⁻¹ ∧
        ‖roughPolynomial f X y (onLine (1 + d + u) 0)‖ ≤ C * (d + u)⁻¹ := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, ?_⟩
  intro f hf X y d u hM hd hu hdu
  let M := X / y
  have hpos : 0 < d + u := by positivity
  have hp := norm_polynomial_le f hf X y (onLine (1 + d + u) 0)
  rw [onLine_re, show -(1 + d + u) = -1 + (-(d + u)) by ring] at hp
  have hh := H M (-(d + u)) hM (by rwa [abs_neg, abs_of_pos hpos])
  rw [ite_eq_right (neg_ne_zero.mpr hpos.ne'), abs_neg, abs_of_pos hpos,
    max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr hpos.le)), mul_one] at hh
  refine ⟨?_, hp.trans (hh.trans (mul_le_mul_of_nonneg_left (by simpa only [one_div] using min_le_right _ _) hC.le))⟩
  have hm := norm_polynomial_le f hf X y (onLine (1 + d - u) 0)
  rw [onLine_re, show -(1 + d - u) = -1 + (u - d) by ring] at hm
  by_cases hu' : u ≤ 2 * d
  · have hh := H M (-d) hM (by rw [abs_neg, abs_of_pos hd]; linarith)
    rw [ite_eq_right (neg_ne_zero.mpr hd.ne'), abs_neg, abs_of_pos hd,
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr hd.le)), mul_one] at hh
    refine hm.trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊M⌋₊,
          (vonMangoldt n * (n : ℝ) ^ (-1 + -d)) * M ^ u := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 := (Finset.mem_Ioc.mp hn).1
        have hnM : (n : ℝ) ≤ M := (Nat.le_floor_iff' hn0.ne').mp (Finset.mem_Ioc.mp hn).2
        rw [show -1 + (u - d) = (-1 + -d) + u by ring, Real.rpow_add (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnM hu)
          (mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (C * d⁻¹) * M ^ u := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hh.trans (mul_le_mul_of_nonneg_left (by simpa only [one_div] using min_le_right _ _) hC.le)) (by positivity)
      _ ≤ 3 * C * M ^ u * (d + u)⁻¹ := by
        have hb : d⁻¹ ≤ 3 * (d + u)⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd hpos]
          linarith
        calc
          _ = (C * M ^ u) * d⁻¹ := by ring
          _ ≤ (C * M ^ u) * (3 * (d + u)⁻¹) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          _ = _ := by ring
  · have hv : 0 < u - d := by linarith
    have hh := H M (u - d) hM (by rw [abs_of_pos hv]; linarith)
    rw [ite_eq_right hv.ne', abs_of_pos hv,
      max_eq_right (Real.one_le_rpow hM hv.le)] at hh
    have hb : (u - d)⁻¹ ≤ 3 * (d + u)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hv hpos]
      linarith
    have hpow : M ^ (u - d) ≤ M ^ u :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    calc
      _ ≤ C * (M ^ (u - d) * min (Real.log (2 * M)) (1 / (u - d))) :=
        hm.trans (hh.trans_eq (by ring))
      _ ≤ C * (M ^ u * (3 * (d + u)⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact mul_le_mul hpow ((min_le_right _ _).trans (by simpa only [one_div] using hb))
          (le_min (Real.log_nonneg (by linarith)) (by positivity)) (by positivity)
      _ = _ := by ring

private theorem continuous_convolution {K P : Type*} [Semiring K] [TopologicalSpace K]
    [ContinuousAdd K] [ContinuousMul K] [TopologicalSpace P] (a b : P → ℕ → K)
    (ha : ∀ n : ℕ, n ≠ 0 → Continuous fun p => a p n)
    (hb : ∀ n : ℕ, n ≠ 0 → Continuous fun p => b p n) (n : ℕ) :
    Continuous fun p => (a p ⍟ b p) n := by
  simp only [LSeries.convolution_def]
  refine continuous_finsetSum _ fun q hq => ?_
  obtain ⟨h₁, h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hq
  exact (ha _ h₁).mul (hb _ h₂)

private theorem continuous_coefficients (f : ArithmeticSequence) (X y : ℝ) (n : ℕ) :
    Continuous fun p : ℝ × ℝ => coefficients f X y p.1 p.2 n := by
  have hs (a : ArithmeticSequence) {r : ℝ × ℝ → ℝ} (hr : Continuous r)
      (n : ℕ) (hn : n ≠ 0) : Continuous fun p => shift a (r p) n := by
    unfold shift
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    exact (Real.continuous_const_rpow (Nat.cast_ne_zero.mpr hn)).comp hr.neg
  have h₁ := hs (polynomialCoefficients f X y) continuous_fst
  have hr : Continuous fun p : ℝ × ℝ => p.1 + 2 * p.2 := by fun_prop
  have h₂ := hs (polynomialCoefficients f X y) hr
  have h₃ := hs (roughPart f y) hr
  exact continuous_convolution (fun _ => smoothPart f y) _ (fun _ _ => continuous_const)
    (fun _ _ => continuous_convolution _ _ h₁
      (fun _ _ => continuous_convolution _ _ h₂ h₃ _) _) n

private theorem continuousOn_integral_prod {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {S : Set P} {F : P × ℝ → E} (hab : a ≤ b)
    (hF : ContinuousOn F (S ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..b, F (x, t)) S := by
  let clamp := fun t : ℝ => min b (max a t)
  have hcl : ∀ t, clamp t ∈ Icc a b := fun t =>
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have hct : ∀ t ∈ Icc a b, clamp t = t := fun t ht =>
    by simp [clamp, max_eq_right ht.1, min_eq_right ht.2]
  have hc : Continuous (fun p : S × ℝ => ((p.1 : P), clamp p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.min (continuous_const.max continuous_snd))
  have hd := hF.comp_continuous hc (fun p => ⟨p.1.property, hcl p.2⟩)
  have hI := continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : S) (t : ℝ) => F (x, clamp t)) hd a b
  rw [continuousOn_iff_continuous_domRestrict]
  refine hI.congr fun x => ?_
  exact intervalIntegral.integral_congr (fun t ht => by
    rw [uIcc_of_le hab] at ht
    rw [hct t ht])

private def rshift (f : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ := f n * (n : ℝ) ^ (-r)

private theorem rshift_convolution (f g : ℕ → ℝ) (r : ℝ) :
    rshift (f ⍟ g) r = rshift f r ⍟ rshift g r := by
  funext n
  simp only [rshift, LSeries.convolution_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← h, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private theorem integral_convolution (f : ℕ → ℝ) (g : ℝ → ℕ → ℝ) (a b : ℝ) (n : ℕ)
    (hg : ∀ n : ℕ, n ≠ 0 → Continuous fun t => g t n) :
    (∫ t in a..b, (f ⍟ g t) n) = (f ⍟ (fun n => ∫ t in a..b, g t n)) n := by
  simp only [LSeries.convolution_def]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
  · intro p hp
    exact (continuous_const.mul (hg _ (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2)).intervalIntegrable _ _

private theorem real_convolution (a b : ℕ → ℝ) (n : ℕ) :
    ((a ⍟ b) n : ℂ) = ((fun n => (a n : ℂ)) ⍟ (fun n => (b n : ℂ))) n := by
  simp [LSeries.convolution_def, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem convolution_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (n : ℕ) : 0 ≤ (a ⍟ b) n := by
  simp only [LSeries.convolution_def]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (ha _) (hb _)

private theorem convolution_mono {a b A B : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hA : ∀ n, a n ≤ A n) (hB : ∀ n, b n ≤ B n) (n : ℕ) :
    (a ⍟ b) n ≤ (A ⍟ B) n := by
  simp only [LSeries.convolution_def]
  exact Finset.sum_le_sum fun p _ => mul_le_mul (hA _) (hB _) (hb _) ((ha _).trans (hA _))

private theorem continuous_rshift {P : Type*} [TopologicalSpace P] (f : ℕ → ℝ)
    {a : P → ℝ} (ha : Continuous a) (n : ℕ) (hn : n ≠ 0) :
    Continuous fun p => rshift f (a p) n :=
  continuous_const.mul ((Real.continuous_const_rpow (Nat.cast_ne_zero.mpr hn)).comp ha.neg)

private theorem integral_log_power_real {x : ℝ} (hx : 0 < x) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, Real.log x * x ^ (-t)) = 1 - x ^ (-b) := by
  have h := integral_log_power hx b
  simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_sub] at h
  exact Complex.ofReal_injective h

private theorem integral_rshift_log (b : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) (a η : ℝ) :
    (2 : ℝ) * (∫ u in (0 : ℝ)..η,
      rshift (fun k => b k * Real.log k) (a + 2 * u) n) =
      rshift (fun k => b k * (1 - (k : ℝ) ^ (-2 * η))) a n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he (u : ℝ) :
      rshift (fun k => b k * Real.log k) (a + 2 * u) n =
        (b n * (n : ℝ) ^ (-a)) * (Real.log n * (n : ℝ) ^ (-(2 * u))) := by
    rw [rshift, neg_add, Real.rpow_add hn']
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  have htwo := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := η) (fun t : ℝ => Real.log n * (n : ℝ) ^ (-t)) 2
  rw [mul_zero, integral_log_power_real hn'] at htwo
  rw [show 2 * (∫ u in (0 : ℝ)..η, Real.log n * (n : ℝ) ^ (-(2 * u))) =
    1 - (n : ℝ) ^ (-(2 * η)) from htwo]
  unfold rshift
  rw [neg_mul]
  ring

/-- Integrate the inner logarithmic derivative first. Dropping its factor
1 - n ^ (-2 * η) gives an upper bound, and integrating the outer logarithmic
derivative then gives a factor at most one. -/
private theorem integrated_double_log (a b g : ℕ → ℝ) (hab : ∀ n, 0 ≤ a n)
    (hbb : ∀ n, 0 ≤ b n) (hg₀ : ∀ n, 0 ≤ g n) (hg : g ⍟ b = fun n => b n * Real.log n)
    (η : ℝ) (hη : 0 ≤ η) (j : ℕ) :
    (2 : ℝ) * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
      (a ⍟ (rshift g α ⍟ (rshift g (α + 2 * u) ⍟ rshift b (α + 2 * u)))) j) ≤
      (a ⍟ b) j := by
  let b₂ := fun n : ℕ => b n * (1 - (n : ℝ) ^ (-2 * η))
  have hb₂ (n : ℕ) (hn : n ≠ 0) : b₂ n ≤ b n := by
    dsimp only [b₂]
    exact mul_le_of_le_one_right (hbb n) (by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-2 * η)])
  have cont (α : ℝ) (n : ℕ) (hn : n ≠ 0) :
      Continuous fun u => (rshift g α ⍟ rshift (g ⍟ b) (α + 2 * u)) n :=
    continuous_convolution (fun _ : ℝ => rshift g α) _ (fun _ _ => continuous_const)
      (continuous_rshift _ (a := fun u : ℝ => α + 2 * u) (by fun_prop)) n
  have hre (α : ℝ) :
      2 * (∫ u in (0 : ℝ)..η,
          (a ⍟ (rshift g α ⍟ (rshift g (α + 2 * u) ⍟ rshift b (α + 2 * u)))) j) =
        (a ⍟ (rshift g α ⍟ rshift b₂ α)) j := by
    simp_rw [← rshift_convolution g b]
    rw [integral_convolution a _ _ _ _ (cont α)]
    simp_rw [integral_convolution (rshift g α) _ _ _ _
      (continuous_rshift _ (a := fun u : ℝ => α + 2 * u) (by fun_prop)), LSeries.convolution_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mul_left_comm]
    have hg' := hg
    simp only [LSeries.convolution_def] at hg'
    rw [hg']
    have hq₀ := (Nat.ne_zero_of_mem_divisorsAntidiagonal hq).2
    exact congrArg (fun x => rshift g α q.1 * x) (integral_rshift_log b q.2 hq₀ α η)
  have cont' (r : ℕ → ℝ) :
      Continuous fun α => (a ⍟ (rshift g α ⍟ rshift r α)) j :=
    continuous_convolution (fun _ : ℝ => a) _ (fun _ _ => continuous_const) (fun n _ =>
      continuous_convolution _ _ (continuous_rshift g continuous_id)
        (continuous_rshift r continuous_id) n) j
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hre]
  refine (intervalIntegral.integral_mono_on hη ((cont' b₂).intervalIntegrable _ _)
    ((cont' b).intervalIntegrable _ _) (fun α _ => ?_)).trans ?_
  · simp only [LSeries.convolution_def]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hab _)
    refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hg₀ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact mul_le_mul_of_nonneg_right (hb₂ _ (Nat.ne_zero_of_mem_divisorsAntidiagonal hq).2)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · simp_rw [← rshift_convolution g b, hg]
    rw [integral_convolution a (fun t => rshift (fun n => b n * Real.log n) t) _ _ _
      (continuous_rshift _ continuous_id)]
    simp only [LSeries.convolution_def]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hab _)
    have hp₀ := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
    simp only [rshift, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_log_power_real
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₀))]
    exact mul_le_of_le_one_right (hbb _) (by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p.2) (-η)])

private theorem integrated_coefficients_norm (f : ArithmeticSequence) (hf : OneBounded f)
    (X y η : ℝ) (hη : 0 ≤ η) (j : ℕ) (hj : j ≠ 0) :
    2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ‖coefficients f X y α u j‖) ≤ 1 := by
  let a : ℕ → ℝ := fun n => (smoothPart unitSequence y n).re
  let b : ℕ → ℝ := fun n => (roughPart unitSequence y n).re
  let g : ℕ → ℝ := fun n => b n * vonMangoldt n
  let G : Finset ℕ := (positiveUpTo (X / y)).filter
    (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y)
  let k : ℕ → ℝ := fun n => if n ∈ G then g n else 0
  have aC (n : ℕ) : (a n : ℂ) = smoothPart unitSequence y n := by
    simp only [a, smoothPart]
    split <;> simp [unitSequence]
  have bC (n : ℕ) : (b n : ℂ) = roughPart unitSequence y n := by
    simp only [b, roughPart]
    split <;> simp [unitSequence]
  have gC (n : ℕ) : (g n : ℂ) = roughMangoldt unitSequence y n := by
    dsimp only [g]
    rw [Complex.ofReal_mul, bC, roughMangoldt, EulerSpec.mangoldtTwist]
  have kC (n : ℕ) : (k n : ℂ) = polynomialCoefficients unitSequence X y n := by
    simp only [k, polynomialCoefficients, ← gC, G]
    split <;> simp
  have a₀ (n : ℕ) : 0 ≤ a n := by unfold a smoothPart; split <;> simp [unitSequence]
  have b₀ (n : ℕ) : 0 ≤ b n := by unfold b roughPart; split <;> simp [unitSequence]
  have g₀ (n : ℕ) : 0 ≤ g n := mul_nonneg (b₀ n) vonMangoldt_nonneg
  have k₀ (n : ℕ) : 0 ≤ k n := by unfold k; split; exact g₀ n; exact le_rfl
  have kg (n : ℕ) : k n ≤ g n := by unfold k; split; exact le_rfl; exact g₀ n
  have hg : g ⍟ b = fun n => b n * Real.log n := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    apply Complex.ofReal_injective
    simp only [real_convolution, gC, bC, Complex.ofReal_mul]
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (fun d m =>
      roughMangoldt unitSequence y d * roughPart unitSequence y m)]
    exact LocalUniformity.Euler.mangoldt_divisor.2 (roughPart unitSequence y)
      (roughMultiplicative unit_multiplicative y) n (Nat.pos_of_ne_zero hn)
  have hab : (a ⍟ b) j = 1 := by
    apply Complex.ofReal_injective
    simp only [real_convolution, aC, bC, Complex.ofReal_one]
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (fun d m => smoothPart unitSequence y d * roughPart unitSequence y m)]
    exact LocalUniformity.LongConvolution.factorization unitSequence unit_multiplicative y j
      (Nat.pos_of_ne_zero hj)
  let C := fun α u : ℝ => (a ⍟ (rshift g α ⍟
    (rshift g (α + 2 * u) ⍟ rshift b (α + 2 * u)))) j
  have hC (α u : ℝ) : ‖coefficients f X y α u j‖ ≤ C α u := by
    refine ((coefficients_majorized f hf X y α u).1 j).trans ?_
    have hr (d : ℕ → ℝ) (e : ArithmeticSequence) (he : ∀ n, (d n : ℂ) = e n)
        (r : ℝ) (n : ℕ) : (rshift d r n : ℂ) = shift e r n := by
      rw [rshift, shift, Complex.ofReal_mul, he]
    have he :
        ((a ⍟ (rshift k α ⍟ (rshift k (α + 2 * u) ⍟ rshift b (α + 2 * u)))) j : ℂ) =
          coefficients unitSequence X y α u j := by
      simp only [real_convolution, aC, hr k _ kC, hr b _ bC, coefficients]
    rw [← he, Complex.ofReal_re]
    have hnonneg (r : ℝ) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
        ∀ n, 0 ≤ rshift v r n := fun n =>
      mul_nonneg (hv n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hmon (r : ℝ) (n : ℕ) : rshift k r n ≤ rshift g r n :=
      mul_le_mul_of_nonneg_right (kg n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinner := convolution_mono (hnonneg (α + 2 * u) k₀) (hnonneg (α + 2 * u) b₀)
      (hmon (α + 2 * u)) (fun _ => le_rfl)
    have hmiddle := convolution_mono (hnonneg α k₀)
      (convolution_nonneg (hnonneg (α + 2 * u) k₀) (hnonneg (α + 2 * u) b₀)) (hmon α) hinner
    exact convolution_mono a₀
      (convolution_nonneg (hnonneg _ k₀)
        (convolution_nonneg (hnonneg _ k₀) (hnonneg _ b₀))) (fun _ => le_rfl) hmiddle j
  have hc₁ : Continuous (Function.uncurry
      (fun α u : ℝ => ‖coefficients f X y α u j‖)) := (continuous_coefficients f X y j).norm
  have hc₂ : Continuous (Function.uncurry C) := by
    have hr : Continuous fun p : ℝ × ℝ => p.1 + 2 * p.2 := by fun_prop
    exact continuous_convolution (fun _ : ℝ × ℝ => a) _ (fun _ _ => continuous_const) (fun n _ =>
      continuous_convolution _ _ (continuous_rshift g continuous_fst) (fun m _ =>
        continuous_convolution _ _ (continuous_rshift g hr) (continuous_rshift b hr) m) n) j
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hη
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc₁ 0 η).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc₂ 0 η).intervalIntegrable _ _)
    (fun α _ => intervalIntegral.integral_mono_on (μ := volume) hη
      ((hc₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hc₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) (fun u _ => hC α u))
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans
    ((integrated_double_log a b g a₀ b₀ g₀ hg η hη j).trans_eq hab)

private theorem near_ratio_bounds {z : ℝ} {j : ℕ}
    (hj : j ∈ comparableIntegers z) :
    0 < j ∧ (1 / 2 : ℝ) ≤ z / j ∧ z / j ≤ 2 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  have hj₀ : 0 < j := (le_max_left _ _).trans h₁
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj₀
  have ha : z / 2 ≤ (j : ℝ) :=
    (Nat.le_ceil (z / 2)).trans (by exact_mod_cast (le_max_right _ _).trans h₁)
  have hb : (j : ℝ) ≤ 2 * z := (Nat.le_floor_iff' hj₀.ne').mp h₂
  exact ⟨hj₀, (le_div_iff₀ hj').2 (by linarith), (div_le_iff₀ hj').2 (by linarith)⟩

private theorem far_weight_bound {z T : ℝ} {j : ℕ} (hz : 0 < z) (hT : 0 < T)
    (hj : 0 < j) (hm : j ∉ comparableIntegers z) :
    PerronSpec.weight T (z / j) ≤ (T * Real.log 2)⁻¹ := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hratio : z / (j : ℝ) < 1 / 2 ∨ 2 < z / (j : ℝ) := by
    by_contra! h
    apply hm
    refine Finset.mem_Icc.mpr ⟨max_le hj (Nat.ceil_le.mpr ?_), (Nat.le_floor_iff' hj.ne').2 ?_⟩
    · linarith [(div_le_iff₀ hj').1 h.2]
    · linarith [(le_div_iff₀ hj').1 h.1]
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ |Real.log (z / (j : ℝ))| := by
    rcases hratio with h | h
    · have hlog := Real.log_le_log (div_pos hz hj') h.le
      rw [show Real.log ((1 : ℝ) / 2) = -Real.log 2 by
        rw [one_div, Real.log_inv]] at hlog
      exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (Real.log_le_log (by norm_num) h.le))
  have hne : z / (j : ℝ) ≠ 1 := by
    intro h
    rw [h, Real.log_one, abs_zero] at hl
    linarith
  unfold PerronSpec.weight
  rw [ite_eq_right hne]
  exact (min_le_right 1 _).trans
    ((inv_le_inv₀ (mul_pos hT (hl₂.trans_le hl)) (mul_pos hT hl₂)).2
      (mul_le_mul_of_nonneg_left hl hT.le))

private theorem nearError_le (f : ArithmeticSequence) (hf : OneBounded f) (X y z : ℝ)
    (hz : 0 < z) (hη : 0 ≤ shiftLimit y) (hT : 0 ≤ truncationHeight X)
    (hσ : ∀ α u, α ∈ Icc 0 (shiftLimit y) → u ∈ Icc 0 (shiftLimit y) →
      integrationLine X - α - u ∈ Icc 0 2) :
    integratedError true f X y z ≤
      4 * ∑ j ∈ comparableIntegers z, PerronSpec.weight (truncationHeight X) (z / j) := by
  let η := shiftLimit y
  let c := integrationLine X
  let T := truncationHeight X
  let J := comparableIntegers z
  let N := J.image (fun j : ℕ => j - 1)
  have hN (n : ℕ) : n ∈ N ↔ n + 1 ∈ J := by
    simp only [N, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, he⟩
      have hj₀ := (near_ratio_bounds hj).1
      rwa [show n + 1 = j by omega]
    · intro hn
      exact ⟨n + 1, hn, by omega⟩
  let F := fun (α u : ℝ) (n : ℕ) => errorTerm f X y z α u n
  let G := fun (α u : ℝ) (n : ℕ) =>
    (4 * PerronSpec.weight T (z / (n + 1 : ℝ))) * ‖coefficients f X y α u (n + 1)‖
  have he (α u : ℝ) :
      (∑' n : ℕ, if decide (n + 1 ∈ J) = true then F α u n else 0) =
        ∑ n ∈ N, F α u n := by
    rw [tsum_eq_sum (s := N)]
    · exact Finset.sum_congr rfl (fun n hn => by simp [(hN n).mp hn])
    · intro n hn
      simp [← hN, hn]
  have hFG (α u : ℝ) (ha : α ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
      (n : ℕ) (hn : n ∈ N) : F α u n ≤ G α u n := by
    have hn' := (hN n).1 hn
    obtain ⟨_, _, hr⟩ := near_ratio_bounds hn'
    have hpow : (z / (n + 1 : ℝ)) ^ (c - α - u) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (c - α - u) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (hσ α u ha hu).1
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (hσ α u ha hu).2
        _ = _ := by norm_num
    dsimp only [F, G, errorTerm, c, T]
    calc
      _ ≤ (‖coefficients f X y α u (n + 1)‖ * 4) *
          PerronSpec.weight (truncationHeight X) (z / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
          (weight_nonneg hT _)
      _ = _ := by ring
  have hF (n : ℕ) : Continuous (Function.uncurry (fun α u => F α u n)) :=
    ((continuous_coefficients f X y (n + 1)).norm.mul
      ((Real.continuous_const_rpow (by positivity : z / (n + 1 : ℝ) ≠ 0)).comp
        (show Continuous (fun p : ℝ × ℝ => c - p.1 - p.2) by fun_prop))).mul continuous_const
  have hG (n : ℕ) : Continuous (Function.uncurry (fun α u => G α u n)) :=
    continuous_const.mul (continuous_coefficients f X y (n + 1)).norm
  change 2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
    ∑' n : ℕ, if decide (n + 1 ∈ J) = true then F α u n else 0) ≤ _
  simp_rw [he]
  have hFs : Continuous (Function.uncurry (fun α u => ∑ n ∈ N, F α u n)) :=
    continuous_finsetSum _ (fun n _ => hF n)
  have hGs : Continuous (Function.uncurry (fun α u => ∑ n ∈ N, G α u n)) :=
    continuous_finsetSum _ (fun n _ => hG n)
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hη
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hFs 0 η).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hGs 0 η).intervalIntegrable _ _)
    (fun α ha => intervalIntegral.integral_mono_on (μ := volume) hη
      ((hFs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hGs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (fun u hu => Finset.sum_le_sum fun n hn => hFG α u ha hu n hn))
  refine (mul_le_mul_of_nonneg_left hInt (by norm_num)).trans ?_
  have hsum (α : ℝ) : (∫ u in (0 : ℝ)..η, ∑ n ∈ N, G α u n) =
      ∑ n ∈ N, ∫ u in (0 : ℝ)..η, G α u n :=
    intervalIntegral.integral_finsetSum (fun n _ =>
      ((hG n).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 η)
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (μ := volume) (fun n _ =>
    (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (hG n) 0 η).intervalIntegrable _ _),
    Finset.mul_sum, Finset.sum_image (fun j hj k hk e => by
      have h₁ := (near_ratio_bounds hj).1
      have h₂ := (near_ratio_bounds hk).1
      omega), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj₀ := (near_ratio_bounds hj).1
  have hidx : j - 1 + 1 = j := by omega
  have hreal : (↑(j - 1) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hidx
  simp only [G, hidx, hreal, intervalIntegral.integral_const_mul]
  have hn := integrated_coefficients_norm f hf X y η hη j hj₀.ne'
  calc
    _ = (4 * PerronSpec.weight T (z / j)) *
        (2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ‖coefficients f X y α u j‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by exact mul_nonneg (by norm_num) (weight_nonneg hT _)) hn

private theorem term_positive_real (a : ArithmeticSequence) (σ : ℝ)
    (hr : ∀ n, (a n).im = 0) (ha : ∀ n, 0 ≤ (a n).re) (n : ℕ) :
    (‖LSeries.term a (σ : ℂ) n‖ : ℂ) = LSeries.term a (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have he : ((a n).re : ℂ) = a n := by
    apply Complex.ext <;> simp [hr]
  rw [LSeries.term_of_ne_zero hn, ← he, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ha _), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

private theorem farErrorPoint_le (f : ArithmeticSequence) (hf : OneBounded f)
    (X y α u z : ℝ) (hz : 0 < z) (hT : 0 < truncationHeight X)
    (hS : LSeriesSummable (smoothPart unitSequence y)
      ((integrationLine X - α - u : ℝ) : ℂ))
    (hR : LSeriesSummable (roughPart unitSequence y)
      ((integrationLine X + u : ℝ) : ℂ)) :
    (∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = false then errorTerm f X y z α u n
      else 0) ≤
      z ^ (integrationLine X - α - u) *
        ‖smoothSeries unitSequence y ((integrationLine X - α - u : ℝ) : ℂ)‖ *
        ‖roughSeries unitSequence y ((integrationLine X + u : ℝ) : ℂ)‖ *
        ‖roughPolynomial unitSequence X y ((integrationLine X - u : ℝ) : ℂ)‖ *
        ‖roughPolynomial unitSequence X y ((integrationLine X + u : ℝ) : ℂ)‖ /
        (truncationHeight X * Real.log 2) := by
  let σ := integrationLine X - α - u
  let T := truncationHeight X
  let b := coefficients unitSequence X y α u
  have hα : (σ : ℂ) + (α : ℂ) = ((integrationLine X - u : ℝ) : ℂ) := by
    norm_cast
    dsimp [σ]
    ring
  have hu : (σ : ℂ) + ((α + 2 * u : ℝ) : ℂ) = ((integrationLine X + u : ℝ) : ℂ) := by
    norm_cast
    dsimp [σ]
    ring
  obtain ⟨hb, hprod⟩ := series_coefficients unitSequence X y α u (σ : ℂ) hS (hu ▸ hR)
  rw [hα, hu] at hprod
  have hcomp := (coefficients_majorized f hf X y α u).1
  have hr := (coefficients_majorized f hf X y α u).2
  have hb₀ (n : ℕ) : 0 ≤ (b n).re := (norm_nonneg _).trans (hcomp n)
  let sup := fun n : ℕ => (z ^ σ / (T * Real.log 2)) * ‖LSeries.term b (σ : ℂ) (n + 1)‖
  have hsup : Summable sup := ((summable_nat_add_iff 1).2 hb.norm).mul_left _
  have hl : 0 < T * Real.log 2 := mul_pos hT (Real.log_pos (by norm_num))
  let e := fun n : ℕ => if decide (n + 1 ∈ comparableIntegers z) = false then
    errorTerm f X y z α u n else 0
  have he₀ (n : ℕ) : 0 ≤ e n := by
    unfold e
    split
    · unfold errorTerm
      exact mul_nonneg (by positivity) (weight_nonneg hT.le _)
    · exact le_rfl
  have hes (n : ℕ) : e n ≤ sup n := by
    by_cases hn : n + 1 ∈ comparableIntegers z
    · change (if decide (n + 1 ∈ comparableIntegers z) = false then _ else 0) ≤ sup n
      rw [decide_eq_true hn]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hz.le _) hl.le) (norm_nonneg _)
    have hk : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hcast : (↑(n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have hbn : (b (n + 1)).re = ‖b (n + 1)‖ := by
      have he : ((b (n + 1)).re : ℂ) = b (n + 1) :=
        Complex.ext (by simp) (by simp [b, hr])
      rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb₀ _), Complex.ofReal_re]
    simp only [e, hn, decide_false, errorTerm, ite_true, sup]
    rw [← hcast, Real.div_rpow hz.le hk.le, LSeries.norm_term_eq,
      ite_eq_right (Nat.succ_ne_zero n), Complex.ofReal_re]
    calc
      _ ≤ (‖b (n + 1)‖ * (z ^ σ / (↑(n + 1 : ℕ) : ℝ) ^ σ)) * (T * Real.log 2)⁻¹ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right ((hcomp _).trans_eq hbn) (by positivity)
        · exact far_weight_bound hz hT (Nat.succ_pos n) hn
        · exact weight_nonneg hT.le _
        · positivity
      _ = _ := by ring
  refine ((hsup.of_nonneg_of_le he₀ hes).tsum_le_tsum hes hsup).trans_eq ?_
  have hnorm : (∑' n : ℕ, ‖LSeries.term b (σ : ℂ) (n + 1)‖) = ‖LSeries b (σ : ℂ)‖ := by
    have hts : (↑(∑' n : ℕ, ‖LSeries.term b (σ : ℂ) (n + 1)‖) : ℂ) = LSeries b (σ : ℂ) := by
      rw [Complex.ofReal_tsum]
      simp_rw [term_positive_real b σ hr hb₀]
      rw [LSeries, hb.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    rw [← hts, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  change (∑' n, sup n) = _
  rw [tsum_mul_left (a := z ^ σ / (T * Real.log 2)), hnorm, hprod]
  simp only [norm_mul]
  ring

private theorem continuousOn_series (a : ArithmeticSequence) (σ : ℝ)
    (h : LSeriesSummable a (σ : ℂ)) :
    ContinuousOn (LSeries a) {s : ℂ | σ ≤ s.re} := by
  refine continuousOn_tsum (fun n => ?_) h.norm (fun n s hs =>
    LSeries.norm_term_le_of_re_le_re a (by
      rw [Complex.ofReal_re]
      exact hs) n)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [LSeries.term_zero] using continuousOn_const (c := (0 : ℂ))
  simp only [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  exact (continuous_const.div (by fun_prop) (fun _ => Complex.exp_ne_zero _)).continuousOn

private theorem continuous_polynomial (f : ArithmeticSequence) (X y : ℝ) :
    Continuous (roughPolynomial f X y) := by
  unfold roughPolynomial
  refine continuous_finsetSum _ fun n hn => ?_
  have hn0 := (mem_positiveUpTo.mp (Finset.mem_filter.mp hn).1).1.ne'
  simp only [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]
  fun_prop

private theorem term_convolution_fun (a b : ArithmeticSequence) (s : ℂ) :
    LSeries.term (a ⍟ b) s = LSeries.term a s ⍟ LSeries.term b s := by
  funext n
  rw [LSeries.term_convolution, LSeries.convolution_def]

private theorem unit_term_properties (f : ArithmeticSequence) (hf : OneBounded f) (X y : ℝ) :
    ∀ a b : ArithmeticSequence,
      ((a = smoothPart f y ∧ b = smoothPart unitSequence y) ∨
       (a = roughPart f y ∧ b = roughPart unitSequence y) ∨
       (a = polynomialCoefficients f X y ∧ b = polynomialCoefficients unitSequence X y)) →
      (∀ n, ‖a n‖ ≤ ‖b n‖) ∧ (∀ n, (b n).im = 0) ∧ (∀ n, 0 ≤ (b n).re) := by
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
    · unfold smoothPart
      split
      next hn =>
        simpa [unitSequence] using hf n
          (Nat.pos_of_ne_zero (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hn).1)
      next => exact le_rfl
    · unfold smoothPart
      split <;> simp [unitSequence]
    · unfold smoothPart
      split <;> simp [unitSequence]
  · refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
    · unfold roughPart
      split
      next hn => simpa [unitSequence] using hf n (Nat.pos_of_ne_zero hn.1)
      next => exact le_rfl
    · unfold roughPart
      split <;> simp [unitSequence]
    · unfold roughPart
      split <;> simp [unitSequence]
  · refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
    · unfold polynomialCoefficients
      split
      next hmem =>
        have hn := (mem_positiveUpTo.mp (Finset.mem_filter.mp hmem).1).1
        simp only [roughMangoldt, EulerSpec.mangoldtTwist, norm_mul]
        exact mul_le_mul_of_nonneg_right (rough_norm_le hf y hn) (norm_nonneg _)
      next => exact le_rfl
    · unfold polynomialCoefficients roughMangoldt EulerSpec.mangoldtTwist roughPart
      split <;> (try split) <;> simp [unitSequence]
    · unfold polynomialCoefficients roughMangoldt EulerSpec.mangoldtTwist roughPart
      split <;> (try split) <;> simp [unitSequence, vonMangoldt_nonneg]

private theorem term_majorized {a b : ArithmeticSequence} (h : ∀ n, ‖a n‖ ≤ ‖b n‖)
    (hi : ∀ n, (b n).im = 0) (hr : ∀ n, 0 ≤ (b n).re)
    (σ τ : ℝ) (hστ : τ ≤ σ) :
    (∀ n, ‖LSeries.term a (σ : ℂ) n‖ ≤ (LSeries.term b (τ : ℂ) n).re) ∧
    (∀ n, (LSeries.term b (τ : ℂ) n).im = 0) := by
  constructor
  · intro n
    have h₁ := LSeries.norm_term_le (σ : ℂ) (h n)
    have h₂ := LSeries.norm_term_le_of_re_le_re b
      (show (τ : ℂ).re ≤ (σ : ℂ).re by simpa using hστ) n
    have he := congrArg Complex.re (term_positive_real b τ hi hr n)
    exact (h₁.trans h₂).trans_eq he
  · intro n
    simpa using (congrArg Complex.im (term_positive_real b τ hi hr n)).symm

/-- Bound each of the four shifted factors at the smallest real part it takes
on the rectangle. Their convolution supplies a summable uniform majorant. -/
private theorem continuous_error_tsum (f : ArithmeticSequence) (hf : OneBounded f)
    (X y z : ℝ) (hz : 1 ≤ z) (hT : 0 ≤ truncationHeight X)
    (hS : LSeriesSummable (smoothPart unitSequence y)
      ((integrationLine X - 2 * shiftLimit y : ℝ) : ℂ))
    (hR : LSeriesSummable (roughPart unitSequence y) (integrationLine X : ℂ))
    (near : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => ∑' n : ℕ,
      if decide (n + 1 ∈ comparableIntegers z) = near then errorTerm f X y z p.1 p.2 n else 0)
      (Icc 0 (shiftLimit y) ×ˢ Icc 0 (shiftLimit y)) := by
  let c := integrationLine X
  let η := shiftLimit y
  let P := polynomialCoefficients unitSequence X y
  let U := LSeries.term (smoothPart unitSequence y) ((c - 2 * η : ℝ) : ℂ)
  let V := LSeries.term P ((c - η : ℝ) : ℂ)
  let W := LSeries.term P (c : ℂ)
  let R := LSeries.term (roughPart unitSequence y) (c : ℂ)
  let B := U ⍟ (V ⍟ (W ⍟ R))
  have hs (a : ArithmeticSequence) (s : ℂ) (ha : LSeriesSummable a s) :
      LSeriesSummable (LSeries.term a s) 0 := by
    show Summable (LSeries.term (LSeries.term a s) 0)
    have he : LSeries.term (LSeries.term a s) 0 = LSeries.term a s := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [LSeries.term_of_ne_zero hn, Complex.cpow_zero]
    rwa [he]
  have hB : LSeriesSummable B 0 :=
    (hs _ _ hS).convolution ((hs _ _ (summable_polynomial _ _ _ _)).convolution
      ((hs _ _ (summable_polynomial _ _ _ _)).convolution (hs _ _ hR)))
  have hb : Summable (fun n : ℕ => z ^ c * ‖B (n + 1)‖) := by
    have h := (summable_nat_add_iff 1).2 hB.norm
    simpa only [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), Complex.cpow_zero, div_one,
      Nat.succ_eq_add_one] using h.mul_left (z ^ c)
  refine continuousOn_tsum (u := fun n : ℕ => z ^ c * ‖B (n + 1)‖) (fun n => ?_) hb ?_
  · by_cases hn : decide (n + 1 ∈ comparableIntegers z) = near
    · simp only [hn, ite_true, errorTerm]
      exact (((continuous_coefficients f X y (n + 1)).norm.mul
        ((Real.continuous_const_rpow (by positivity : z / (n + 1 : ℝ) ≠ 0)).comp
          (show Continuous (fun p : ℝ × ℝ => c - p.1 - p.2) by fun_prop))).mul
          continuous_const).continuousOn
    · simp only [hn, ite_false]
      exact continuousOn_const
  · intro n p hp
    have hz' : 0 < z := zero_lt_one.trans_le hz
    have hb₀ : 0 ≤ z ^ c * ‖B (n + 1)‖ := by positivity
    by_cases hn : decide (n + 1 ∈ comparableIntegers z) = near
    · simp only [hn, ite_true]
      obtain ⟨⟨ha₀, haη⟩, ⟨hu₀, huη⟩⟩ := hp
      let σ := c - p.1 - p.2
      have hσ₁ : c - 2 * η ≤ σ := by dsimp [σ, η]; linarith
      have hσ₂ : c - η ≤ σ + p.1 := by dsimp [σ, η]; linarith
      have hσ₃ : c ≤ σ + (p.1 + 2 * p.2) := by dsimp [σ]; linarith
      have hS' := unit_term_properties f hf X y _ _ (Or.inl ⟨rfl, rfl⟩)
      have hR' := unit_term_properties f hf X y _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hP' := unit_term_properties f hf X y _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
      obtain ⟨h₁, i₁⟩ := term_majorized hS'.1 hS'.2.1 hS'.2.2 σ (c - 2 * η) hσ₁
      obtain ⟨h₂, i₂⟩ := term_majorized hP'.1 hP'.2.1 hP'.2.2 (σ + p.1) (c - η) hσ₂
      obtain ⟨h₃, i₃⟩ := term_majorized hP'.1 hP'.2.1 hP'.2.2 (σ + (p.1 + 2 * p.2)) c hσ₃
      obtain ⟨h₄, i₄⟩ := term_majorized hR'.1 hR'.2.1 hR'.2.2 (σ + (p.1 + 2 * p.2)) c hσ₃
      obtain ⟨h₅, i₅⟩ := norm_convolution_le h₃ h₄ i₃ i₄
      obtain ⟨h₆, i₆⟩ := norm_convolution_le h₂ h₅ i₂ i₅
      have hterm := (norm_convolution_le h₁ h₆ i₁ i₆).1 (n + 1)
      simp only [Complex.ofReal_add] at hterm
      have hs' (a : ArithmeticSequence) (r : ℝ) :
          LSeries.term (shift a r) (σ : ℂ) = LSeries.term a ((σ : ℂ) + (r : ℂ)) := by
        funext k
        exact term_shift a r (σ : ℂ) k
      have ht :
          ‖LSeries.term (coefficients f X y p.1 p.2) (σ : ℂ) (n + 1)‖ ≤ ‖B (n + 1)‖ := by
        unfold coefficients
        simp only [term_convolution_fun, hs', Complex.ofReal_add]
        exact hterm.trans (Complex.re_le_norm _)
      have hpow : z ^ σ ≤ z ^ c :=
        Real.rpow_le_rpow_of_exponent_le hz (by dsimp [σ]; linarith)
      have he :
          ‖errorTerm f X y z p.1 p.2 n‖ =
            z ^ σ * ‖LSeries.term (coefficients f X y p.1 p.2) (σ : ℂ) (n + 1)‖ *
              PerronSpec.weight (truncationHeight X) (z / (n + 1 : ℝ)) := by
        unfold errorTerm
        change ‖‖_‖ * (z / (n + 1 : ℝ)) ^ σ * _‖ = _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (weight_nonneg hT _)),
          Real.div_rpow hz'.le (by positivity), LSeries.norm_term_eq,
          ite_eq_right (Nat.succ_ne_zero n), Complex.ofReal_re]
        push_cast
        ring
      rw [he]
      exact (mul_le_of_le_one_right (by positivity) (weight_le_one _ _)).trans
        (mul_le_mul hpow ht (norm_nonneg _) (Real.rpow_nonneg hz'.le _))
    · simpa [hn] using hb₀

private theorem integral_inv_cube_le {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) :
    (∫ u in (0 : ℝ)..η, (d + u)⁻¹ ^ 3) ≤ (d⁻¹)^2 / 2 := by
  have he (x : ℝ) : x⁻¹ ^ 3 = x ^ (-3 : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat, inv_pow]
  simp_rw [he]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := η)
    (fun x : ℝ => x ^ (-3 : ℝ)) d
  rw [h, add_zero, integral_rpow (Or.inr ⟨by norm_num, by
    rw [uIcc_of_le (by linarith : d ≤ d + η)]
    exact fun hm => not_le_of_gt hd hm.1⟩)]
  norm_num
  linarith [inv_nonneg.mpr (sq_nonneg (d + η))]

private theorem integrate_far_bound (f : ArithmeticSequence) (X y z d K : ℝ)
    (hz : 1 < z) (hη : 0 ≤ shiftLimit y) (hd : 0 < d) (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => ∑' n : ℕ,
      if decide (n + 1 ∈ comparableIntegers z) = false then errorTerm f X y z p.1 p.2 n else 0)
      (Icc 0 (shiftLimit y) ×ˢ Icc 0 (shiftLimit y)))
    (hpoint : ∀ α u, α ∈ Icc 0 (shiftLimit y) → u ∈ Icc 0 (shiftLimit y) →
      (∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = false then errorTerm f X y z α u n else 0)
        ≤ K * z ^ (-α) * (d + u)⁻¹ ^ 3) :
    integratedError false f X y z ≤ K * ((d⁻¹)^2 / Real.log z) := by
  let η := shiftLimit y
  let b := fun u : ℝ => (d + u)⁻¹ ^ 3
  let H := fun p : ℝ × ℝ => K * z ^ (-p.1) * b p.2
  let F := fun p : ℝ × ℝ => ∑' n : ℕ,
    if decide (n + 1 ∈ comparableIntegers z) = false then errorTerm f X y z p.1 p.2 n else 0
  have hb : ContinuousOn b (Icc 0 η) := by
    apply ContinuousOn.pow
    exact (show Continuous (fun u : ℝ => d + u) by fun_prop).continuousOn.inv₀
      (fun u hu => (add_pos_of_pos_of_nonneg hd hu.1).ne')
  have hh : ContinuousOn H (Icc 0 η ×ˢ Icc 0 η) :=
    (continuous_const.mul ((Real.continuous_const_rpow (by positivity : z ≠ 0)).comp
      continuous_fst.neg)).continuousOn.mul (hb.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hm (α : ℝ) (ha : α ∈ Icc 0 η) :
      (∫ u in (0 : ℝ)..η, F (α, u)) ≤ ∫ u in (0 : ℝ)..η, H (α, u) := by
    refine intervalIntegral.integral_mono_on hη ?_ ?_ (fun u hu => hpoint α u ha hu)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hη]
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨ha, hu⟩)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hη]
      exact hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨ha, hu⟩)
  have hFH : (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, F (α, u)) ≤
      ∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, H (α, u) := by
    refine intervalIntegral.integral_mono_on hη ?_ ?_ hm
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hη]
      exact continuousOn_integral_prod hη hcont
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hη]
      exact continuousOn_integral_prod hη hh
  refine (mul_le_mul_of_nonneg_left hFH (by norm_num)).trans ?_
  simp only [H, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have ha := integral_decaying_power (η := η) hz
  have hb₂ := integral_inv_cube_le hd hη
  have hb₀ : 0 ≤ ∫ u in (0 : ℝ)..η, b u :=
    intervalIntegral.integral_nonneg hη fun u hu => by
      dsimp [b]
      have := hu.1
      positivity
  have hc : 0 ≤ (1 / Real.log z) := by
    have := Real.log_pos hz
    positivity
  calc
    _ = 2 * K * ((∫ α in (0 : ℝ)..η, z ^ (-α)) * ∫ u in (0 : ℝ)..η, b u) := by ring
    _ ≤ 2 * K * ((1 / Real.log z) * ((d⁻¹)^2 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb₂ hb₀ hc) (by positivity)
    _ = _ := by ring

private theorem summable_on_higher_line {a : ArithmeticSequence} {σ : ℝ} {s : ℂ}
    (h : LSeriesSummable a (σ : ℂ)) (hs : σ ≤ s.re) : LSeriesSummable a s := by
  apply Summable.of_norm
  exact h.norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => LSeries.norm_term_le_of_re_le_re a (by rwa [Complex.ofReal_re]) n)

private theorem summable_rough (f : ArithmeticSequence) (hf : OneBounded f)
    (y : ℝ) (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (roughPart f y) s := by
  exact ((LocalUniformity.Euler.series_convergence _ (roughOneBounded hf y)).2 s hs).of_norm

private theorem roughSeries_le (f : ArithmeticSequence) (hf : OneBounded f) (y σ : ℝ)
    (hσ : 1 < σ) (hζ : (σ - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2) :
    ‖roughSeries f y (σ : ℂ)‖ ≤ 2 * (σ - 1)⁻¹ := by
  have hbound (n : ℕ) : ‖LSeries.term (roughPart f y) (σ : ℂ) n‖ ≤ 1 / (n : ℝ) ^ σ := by
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    split
    · positivity
    next hn =>
      exact div_le_div_of_nonneg_right (roughOneBounded hf y n (Nat.pos_of_ne_zero hn))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp := Real.summable_one_div_nat_rpow.mpr hσ
  have hs := hp.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hbound hp).trans ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hσ), mul_comm]
  exact hζ

private theorem farError_le (f : ArithmeticSequence) (hf : OneBounded f)
    (X y z : ℝ) (Cs Cp : ℝ) (hCs : 0 < Cs) (hCp : 0 < Cp)
    (hy : 1 < y) (hz : 1 < z) (hzX : z ≤ X) (hM₀ : 1 ≤ X / y) (hM : X / y ≤ z)
    (hlogz : Real.log X / 2 ≤ Real.log z)
    (hT : 0 < truncationHeight X)
    (hS : ∀ σ : ℝ, 1 - 2 * shiftLimit y ≤ σ →
      LSeriesSummable (smoothPart unitSequence y) (σ : ℂ) ∧
        ‖smoothSeries unitSequence y (σ : ℂ)‖ ≤ Cs * Real.log y)
    (hζ : ∀ u ∈ Icc 0 (shiftLimit y), let σ := integrationLine X + u
      (σ - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2)
    (hP : ∀ u ∈ Icc 0 (shiftLimit y), let d := (Real.log X)⁻¹
      ‖roughPolynomial unitSequence X y ((integrationLine X - u : ℝ) : ℂ)‖ ≤
        3 * Cp * (X / y) ^ u * (d + u)⁻¹ ∧
      ‖roughPolynomial unitSequence X y ((integrationLine X + u : ℝ) : ℂ)‖ ≤ Cp * (d + u)⁻¹) :
    integratedError false f X y z ≤
      (12 * Real.exp 1 * Cs * Cp ^ 2 / Real.log 2) *
        (z * Real.log X * Real.log y / truncationHeight X) := by
  let η := shiftLimit y
  let c := integrationLine X
  let T := truncationHeight X
  let logX := Real.log X
  let d := logX⁻¹
  let K := 6 * Real.exp 1 * Cs * Cp ^ 2 / Real.log 2 * (z * Real.log y / T)
  have hz₀ : 0 < z := zero_lt_one.trans hz
  have hX : 1 < X := hz.trans_le hzX
  have hlogX : 0 < logX := Real.log_pos hX
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := inv_pos.mpr hlogX
  have hc : c = 1 + d := by simp [c, integrationLine, d, logX, one_div]
  have hη : 0 ≤ η := by unfold η shiftLimit; positivity
  have ht₁ : LSeriesSummable (smoothPart unitSequence y) ((c - 2 * η : ℝ) : ℂ) :=
    (hS _ (by change 1 - 2 * η ≤ c - 2 * η; linarith)).1
  have ht₂ : LSeriesSummable (roughPart unitSequence y) (c : ℂ) :=
    summable_rough unitSequence unit_bounded y _ (by rw [Complex.ofReal_re, hc]; linarith)
  have hcont := continuous_error_tsum f hf X y z hz.le hT.le ht₁ ht₂ false
  have hK : 0 ≤ K := by dsimp [K, T]; positivity
  have hint := integrate_far_bound f X y z d K hz hη hd hK hcont
  have hpoint (α u : ℝ) (ha : α ∈ Icc 0 η) (hu : u ∈ Icc 0 η) :
      (∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = false then errorTerm f X y z α u n else 0)
        ≤ K * z ^ (-α) * (d + u)⁻¹ ^ 3 := by
    let σ := c - α - u
    let B := (d + u)⁻¹
    have hB : 0 ≤ B := inv_nonneg.mpr (add_nonneg hd.le hu.1)
    have hs := hS σ (by change 1 - 2 * η ≤ c - α - u; linarith [ha.2, hu.2])
    have hr₀ : 1 < c + u := by linarith [hu.1]
    have hr := summable_rough unitSequence unit_bounded y ((c + u : ℝ) : ℂ)
      (by rwa [Complex.ofReal_re])
    have hrough := roughSeries_le unitSequence unit_bounded y (c + u) hr₀ (hζ u hu)
    have hrough' : ‖roughSeries unitSequence y ((c + u : ℝ) : ℂ)‖ ≤ 2 * B := by
      rw [show c + u - 1 = d + u by linarith] at hrough
      exact hrough
    obtain ⟨hp₁, hp₂⟩ := hP u hu
    refine (farErrorPoint_le f hf X y α u z hz₀ hT hs.1 hr).trans ?_
    have hnum :
        z ^ σ * ‖smoothSeries unitSequence y (σ : ℂ)‖ *
          ‖roughSeries unitSequence y ((c + u : ℝ) : ℂ)‖ *
          ‖roughPolynomial unitSequence X y ((c - u : ℝ) : ℂ)‖ *
          ‖roughPolynomial unitSequence X y ((c + u : ℝ) : ℂ)‖ ≤
        z ^ σ * (Cs * Real.log y) * (2 * B) * (3 * Cp * (X / y) ^ u * B) * (Cp * B) := by
      have hss := hs.2
      gcongr
    refine (div_le_div_of_nonneg_right hnum (mul_nonneg hT.le hlog₂.le)).trans ?_
    have hzpow : z ^ d ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hz₀]
      apply Real.exp_le_exp.mpr
      have hl := Real.log_le_log hz₀ hzX
      change Real.log z ≤ logX at hl
      calc
        Real.log z * d ≤ logX * d := mul_le_mul_of_nonneg_right hl hd.le
        _ = 1 := mul_inv_cancel₀ hlogX.ne'
    have hzσ : z ^ σ * (X / y) ^ u ≤ z * Real.exp 1 * z ^ (-α) := by
      rw [show σ = 1 + d + (-α) + (-u) by dsimp [σ]; linarith,
        Real.rpow_add hz₀, Real.rpow_add hz₀, Real.rpow_add hz₀, Real.rpow_one,
        show z ^ (-u) = (z ^ u)⁻¹ from Real.rpow_neg hz₀.le u]
      have hm : (X / y) ^ u ≤ z ^ u := Real.rpow_le_rpow (by linarith) hM hu.1
      calc
        _ = (z * z ^ d * z ^ (-α)) * ((X / y) ^ u / z ^ u) := by ring
        _ ≤ (z * Real.exp 1 * z ^ (-α)) * 1 :=
          mul_le_mul (by gcongr) ((div_le_one (Real.rpow_pos_of_pos hz₀ _)).2 hm)
            (by positivity) (by positivity)
        _ = _ := mul_one _
    calc
      _ = (z ^ σ * (X / y) ^ u) * (6 * Cs * Cp ^ 2 * Real.log y * B ^ 3 / (T * Real.log 2)) := by ring
      _ ≤ (z * Real.exp 1 * z ^ (-α)) * (6 * Cs * Cp ^ 2 * Real.log y * B ^ 3 /
          (T * Real.log 2)) := mul_le_mul_of_nonneg_right hzσ (by positivity)
      _ = _ := by dsimp [K, B]; ring
  refine (hint hpoint).trans ?_
  have hlogz' : 0 < Real.log z := Real.log_pos hz
  have hinv : (d⁻¹)^2 / Real.log z ≤ 2 * logX := by
    rw [show d⁻¹ = logX by simp [d], div_le_iff₀ hlogz']
    exact (show logX ^ 2 = (logX / 2) * (2 * logX) by ring).le.trans
      (by rw [mul_comm (2 * logX)]; gcongr)
  exact (mul_le_mul_of_nonneg_left hinv hK).trans_eq (by dsimp [K, logX, T]; ring)

private theorem integralOn_slice {E : Type*} [NormedAddCommGroup E]
    {η : ℝ} (hη : 0 ≤ η) {F : ℝ × ℝ → E} {α : ℝ} (ha : α ∈ Icc 0 η)
    (hF : ContinuousOn F (Icc 0 η ×ˢ Icc 0 η)) :
    IntervalIntegrable (fun u => F (α, u)) volume 0 η := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hη]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨ha, hu⟩)

private theorem integralOn_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ} (hη : 0 ≤ η) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (Icc 0 η ×ˢ Icc 0 η)) :
    IntervalIntegrable (fun α => ∫ u in (0 : ℝ)..η, F (α, u)) volume 0 η := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hη]
  exact continuousOn_integral_prod hη hF

private theorem integral₂_mono {η : ℝ} (hη : 0 ≤ η) {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 η ×ˢ Icc 0 η)) (hG : ContinuousOn G (Icc 0 η ×ˢ Icc 0 η))
    (H : ∀ p ∈ Icc 0 η ×ˢ Icc 0 η, F p ≤ G p) :
    (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, F (α, u)) ≤
      (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, G (α, u)) :=
  intervalIntegral.integral_mono_on hη (integralOn_outer hη hF) (integralOn_outer hη hG)
    (fun α ha => intervalIntegral.integral_mono_on hη (integralOn_slice hη ha hF)
      (integralOn_slice hη ha hG) (fun u hu => H (α, u) ⟨ha, hu⟩))

private theorem norm_integral₂_le {η : ℝ} (hη : 0 ≤ η) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc 0 η ×ˢ Icc 0 η)) :
    ‖∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, F (α, u)‖ ≤
      ∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ‖F (α, u)‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hη).trans ?_
  exact intervalIntegral.integral_mono_on hη (integralOn_outer hη hF).norm
    (integralOn_outer hη hF.norm) (fun _ _ => intervalIntegral.norm_integral_le_integral_norm hη)

private def contourIntegrand (f : ArithmeticSequence) (X y z α u t : ℝ) : ℂ :=
  let s := onLine (integrationLine X) t
  let q := s - (α : ℂ) - (u : ℂ)
  smoothSeries f y q * roughSeries f y (s + (u : ℂ)) *
    roughPolynomial f X y (s - (u : ℂ)) * roughPolynomial f X y (s + (u : ℂ)) *
    positivePower z q / q

private theorem continuousOn_contour (f : ArithmeticSequence) (X y z : ℝ)
    (hS : LSeriesSummable (smoothPart f y) ((integrationLine X - 2 * shiftLimit y : ℝ) : ℂ))
    (hR : LSeriesSummable (roughPart f y) (integrationLine X : ℂ))
    (hpos : 0 < integrationLine X - 2 * shiftLimit y) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => contourIntegrand f X y z p.1.1 p.1.2 p.2)
      ((Icc 0 (shiftLimit y) ×ˢ Icc 0 (shiftLimit y)) ×ˢ
        Icc (-truncationHeight X) (truncationHeight X)) := by
  let c := integrationLine X
  let η := shiftLimit y
  let D := (Icc 0 η ×ˢ Icc 0 η) ×ˢ Icc (-truncationHeight X) (truncationHeight X)
  let s := fun p : (ℝ × ℝ) × ℝ => onLine c p.2
  let q := fun p : (ℝ × ℝ) × ℝ => s p - (p.1.1 : ℂ) - (p.1.2 : ℂ)
  let a := fun p : (ℝ × ℝ) × ℝ => s p + (p.1.2 : ℂ)
  let b := fun p : (ℝ × ℝ) × ℝ => s p - (p.1.2 : ℂ)
  have hsc : Continuous s := by unfold s onLine; fun_prop
  have hqc : Continuous q := by unfold q; fun_prop
  have hac : Continuous a := by unfold a; fun_prop
  have hbc : Continuous b := by unfold b; fun_prop
  have hq (p : (ℝ × ℝ) × ℝ) (hp : p ∈ D) : c - 2 * η ≤ (q p).re := by
    simp only [q, Complex.sub_re, s, onLine_re, Complex.ofReal_re]
    linarith [hp.1.1.2, hp.1.2.2]
  have ha (p : (ℝ × ℝ) × ℝ) (hp : p ∈ D) : c ≤ (a p).re := by
    simp only [a, Complex.add_re, s, onLine_re, Complex.ofReal_re]
    linarith [hp.1.2.1]
  have hs' := (continuousOn_series _ (c - 2 * η) hS).comp hqc.continuousOn hq
  have hr' := (continuousOn_series _ c hR).comp hac.continuousOn ha
  have hpow : Continuous fun p => positivePower z (q p) := by unfold positivePower; fun_prop
  have hnz (p : (ℝ × ℝ) × ℝ) (hp : p ∈ D) : q p ≠ 0 := by
    intro e
    have he := hq p hp
    rw [e, Complex.zero_re] at he
    linarith
  exact ((((hs'.mul hr').mul ((continuous_polynomial f X y).comp hbc).continuousOn).mul
    ((continuous_polynomial f X y).comp hac).continuousOn).mul hpow.continuousOn).div
      hqc.continuousOn hnz

private theorem perronIntegrated_le (f : ArithmeticSequence) (hf : OneBounded f)
    (X y z K : ℝ) (hy : 0 < y) (hz : 1 ≤ z) (hzX : z ≤ X)
    (hη : 0 ≤ shiftLimit y) (hT : 1 ≤ truncationHeight X)
    (hpos : 0 < integrationLine X - 2 * shiftLimit y)
    (hS : LSeriesSummable (smoothPart f y) ((integrationLine X - 2 * shiftLimit y : ℝ) : ℂ))
    (hSu : LSeriesSummable (smoothPart unitSequence y) ((integrationLine X - 2 * shiftLimit y : ℝ) : ℂ))
    (hR : LSeriesSummable (roughPart f y) (integrationLine X : ℂ))
    (hRu : LSeriesSummable (roughPart unitSequence y) (integrationLine X : ℂ))
    (hPerron : ∀ (b : ArithmeticSequence) (c T x : ℝ), 0 < c → 1 ≤ T → 0 < x →
      absolutelyConvergent b c →
      ‖(∑ n ∈ initialSegment ⌊x⌋₊, b n) - verticalTerm b c T x‖ ≤ K * errorSum b c T x) :
    ‖commonIntegral f y z - verticalIntegral f X y z‖ ≤ K *
      (integratedError true f X y z + integratedError false f X y z) := by
  let η := shiftLimit y
  let c := integrationLine X
  let T := truncationHeight X
  let D := Icc 0 η ×ˢ Icc 0 η
  let F := fun p : ℝ × ℝ => ∑ j ∈ positiveUpTo z, coefficients f X y p.1 p.2 j
  let G := fun p : ℝ × ℝ =>
    (∫ t in -T..T, contourIntegrand f X y z p.1 p.2 t) / (↑(2 * Real.pi) : ℂ)
  let E := fun near (p : ℝ × ℝ) => ∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = near then
    errorTerm f X y z p.1 p.2 n else 0
  have hTc : -T ≤ T := by change 1 ≤ T at hT; linarith
  have hFc : ContinuousOn F D :=
    (continuous_finsetSum _ (fun j _ => continuous_coefficients f X y j)).continuousOn
  have hGc : ContinuousOn G D :=
    (continuousOn_integral_prod hTc (continuousOn_contour f X y z hS hR hpos)).div_const _
  have hEc : ∀ b, ContinuousOn (E b) D := continuous_error_tsum f hf X y z hz
    (zero_le_one.trans hT) hSu hRu
  have hpoint (p : ℝ × ℝ) (hp : p ∈ D) : ‖F p - G p‖ ≤ K * (E true p + E false p) := by
    let σ := c - p.1 - p.2
    have hq : c - 2 * η ≤ σ := by dsimp [σ]; linarith [hp.1.2, hp.2.2]
    have hs (t : ℝ) : LSeriesSummable (smoothPart f y) (onLine σ t) :=
      summable_on_higher_line hS (by rwa [onLine_re])
    have hr (t : ℝ) : LSeriesSummable (roughPart f y) (onLine (c + p.2) t) :=
      summable_on_higher_line hR (by rw [onLine_re]; linarith [hp.2.1])
    have hq₀ : 0 < σ := hpos.trans_le hq
    have hne : (σ : ℂ) + ((p.1 + 2 * p.2 : ℝ) : ℂ) = onLine (c + p.2) 0 := by
      unfold onLine σ
      push_cast
      ring
    have hcoef := (series_coefficients f X y p.1 p.2 (σ : ℂ)
      (summable_on_higher_line hS (by rwa [Complex.ofReal_re])) (hne ▸ hr 0)).1
    have habs := perronConverges _ σ hcoef
    have hg := verticalTerm_eq f X y z p.1 p.2 hs hr
    have he := errorSum_split f X y z p.1 p.2 (zero_lt_one.trans_le hz)
      (zero_le_one.trans hT) habs
    have hh := hPerron _ σ T z hq₀ hT (zero_lt_one.trans_le hz) habs
    rwa [hg, he] at hh
  have hFI : (2 : ℝ) • (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, F (α, u)) =
      commonIntegral f y z := integrate_coefficients f X y z hzX hy
  have hGI : (2 : ℝ) • (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, G (α, u)) =
      verticalIntegral f X y z := by
    unfold G verticalIntegral
    simp only [intervalIntegral.integral_div, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, contourIntegrand]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  rw [← hFI, ← hGI, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub (α : ℝ) (ha : α ∈ uIcc 0 η) :
      (∫ u in (0 : ℝ)..η, F (α, u)) - (∫ u in (0 : ℝ)..η, G (α, u)) =
        ∫ u in (0 : ℝ)..η, (F - G) (α, u) := by
    rw [uIcc_of_le hη] at ha
    exact (intervalIntegral.integral_sub (integralOn_slice hη ha hFc)
      (integralOn_slice hη ha hGc)).symm
  rw [← intervalIntegral.integral_sub (integralOn_outer hη hFc) (integralOn_outer hη hGc),
    intervalIntegral.integral_congr hsub]
  refine (mul_le_mul_of_nonneg_left (norm_integral₂_le hη (hFc.sub hGc)) (by norm_num)).trans ?_
  have hmono := integral₂_mono hη (hFc.sub hGc).norm
    ((continuousOn_const (c := K)).mul ((hEc true).add (hEc false))) hpoint
  refine (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans_eq ?_
  have hadd (α : ℝ) (ha : α ∈ uIcc 0 η) :
      (∫ u in (0 : ℝ)..η, E true (α, u) + E false (α, u)) =
        (∫ u in (0 : ℝ)..η, E true (α, u)) + ∫ u in (0 : ℝ)..η, E false (α, u) := by
    rw [uIcc_of_le hη] at ha
    exact intervalIntegral.integral_add (integralOn_slice hη ha (hEc true))
      (integralOn_slice hη ha (hEc false))
  change 2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, K * (E true (α, u) + E false (α, u))) = _
  simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr hadd, intervalIntegral.integral_add
      (integralOn_outer hη (hEc true)) (integralOn_outer hη (hEc false))]
  unfold integratedError
  change _ = K * (2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, E true (α, u)) +
    2 * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, E false (α, u)))
  ring

open Filter in
private theorem large_scales {Δ Y ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X ∧
      ∀ w z : ℝ, 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) → (z = X ∨ z = X / w) →
        let y := splitPoint Δ X w
        let d := (Real.log X)⁻¹
        Y ≤ y ∧ 1 ≤ Real.log y ∧ 1 < z ∧ z ≤ X ∧ Real.log X / 2 ≤ Real.log z ∧
          1 ≤ X / y ∧ X / y ≤ z ∧ 1 ≤ truncationHeight X ∧ truncationHeight X ≤ z ∧
          0 < d ∧ d ≤ 1 / 4 ∧ 0 < shiftLimit y ∧ shiftLimit y ≤ 1 / 4 ∧
          d + shiftLimit y < ε := by
  let a := min (1 / 4 : ℝ) (ε / 3)
  let ρ := WidthSpec.rho0 Δ
  let e := 6 / ρ
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ' : ρ ≤ 1 / 16 := min_le_right _ _
  have he : 1 ≤ e := (le_div_iff₀ hρ).2 (by linarith)
  have h₁ := (isLittleO_log_rpow_rpow_atTop e
    (show (0 : ℝ) < 1 / 3 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  have h₂ := (isLittleO_log_rpow_rpow_atTop 3
    (show (0 : ℝ) < 2 / 3 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max Y (Real.exp a⁻¹))),
    h₁, h₂] with X hX hXY hpow hT
  let logX := Real.log X
  have hL : 1 ≤ logX := (le_max_left _ _).trans hXY
  refine ⟨hL, ?_⟩
  intro w z hw hw' hz
  let y := splitPoint Δ X w
  let d := logX⁻¹
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hLL : logX ≤ logX ^ e := by
    conv_lhs => rw [← Real.rpow_one logX]
    exact Real.rpow_le_rpow_of_exponent_le hL he
  have hLy : logX ≤ y := hLL.trans (le_max_right _ _)
  have hY : Y ≤ y := (le_max_left Y _).trans ((le_max_right 1 _).trans (hXY.trans hLy))
  have hEy : Real.exp a⁻¹ ≤ y := (le_max_right Y _).trans ((le_max_right 1 _).trans (hXY.trans hLy))
  have hy₀ : 0 < y := (Real.exp_pos _).trans_le hEy
  have hlogy : a⁻¹ ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a⁻¹) hEy
  have ha₁ : a ≤ 1 / 4 := min_le_left _ _
  have haε : a ≤ ε / 3 := min_le_right _ _
  have haBig : (4 : ℝ) ≤ a⁻¹ := by
    have hi := (inv_le_inv₀ (show (0 : ℝ) < 1 / 4 by norm_num) ha).2 ha₁
    norm_num at hi
    exact hi
  have hlogy' : 1 ≤ Real.log y := by linarith
  have hη₀ : 0 < shiftLimit y := by unfold shiftLimit; positivity
  have hη : shiftLimit y ≤ a := by
    have h := (inv_le_inv₀ (by positivity : 0 < Real.log y) (inv_pos.mpr ha)).2 hlogy
    simpa only [shiftLimit, one_div, inv_inv] using h
  have hlogX' : a⁻¹ ≤ logX := by
    have h := (le_max_right Y (Real.exp a⁻¹)).trans ((le_max_right 1 _).trans hXY)
    exact (Real.add_one_le_exp a⁻¹).trans h |> fun h => by linarith
  have hd : d ≤ a := by
    simpa only [d, inv_inv] using
      (inv_le_inv₀ (by positivity : 0 < logX) (inv_pos.mpr ha)).2 hlogX'
  have hyX : y ≤ X ^ (1 / 3 : ℝ) := by
    refine max_le hw' ?_
    change ‖logX ^ e‖ ≤ 1 * ‖X ^ (1 / 3 : ℝ)‖ at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _), one_mul] at hpow
    exact hpow
  have hyX' : y ≤ X := hyX.trans (by
    conv_rhs => rw [← Real.rpow_one X]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num))
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hz₀ : 0 < z := by rcases hz with rfl | rfl <;> positivity
  have hzX : z ≤ X := by
    rcases hz with rfl | rfl
    · rfl
    · exact div_le_self hX₀.le hw
  have hlogz : (2 / 3 : ℝ) * logX ≤ Real.log z := by
    rcases hz with rfl | rfl
    · linarith
    · rw [Real.log_div hX₀.ne' hw₀.ne']
      have hh := Real.log_le_log hw₀ hw'
      rw [Real.log_rpow hX₀] at hh
      linarith
  have hz₁ : 1 < z := by
    by_contra! h
    have := Real.log_nonpos hz₀.le h
    linarith
  have hzlower : X ^ (2 / 3 : ℝ) ≤ z := by
    rw [Real.rpow_def_of_pos hX₀, ← Real.exp_log hz₀]
    exact Real.exp_le_exp.mpr (by linarith)
  have hT' : truncationHeight X ≤ X ^ (2 / 3 : ℝ) := by
    change ‖logX ^ (3 : ℝ)‖ ≤ 1 * ‖X ^ (2 / 3 : ℝ)‖ at hT
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _), one_mul, Real.rpow_ofNat] at hT
    exact hT
  have hyw : w ≤ y := le_max_left _ _
  have hM : X / y ≤ z := by
    rcases hz with rfl | rfl
    · exact div_le_self hX₀.le (hL.trans hLy)
    · exact div_le_div_of_nonneg_left hX₀.le hw₀ hyw
  exact ⟨hY, hlogy', hz₁, hzX, by linarith, (le_div_iff₀ hy₀).2 (by simpa using hyX'), hM,
    one_le_pow₀ hL, hT'.trans hzlower, by positivity, hd.trans ha₁, hη₀,
    hη.trans ha₁, by linarith⟩

set_option maxHeartbeats 800000 in
theorem common_integral : commonIntegralStatement := by
  intro Δ hΔ hΔ'
  obtain ⟨Cs, Y, hCs, _, HS⟩ := LocalUniformity.LongConvolution.smoothAbsolute
  obtain ⟨Cp, hCp, HP⟩ := polynomial_bounds LocalUniformity.Ordinary.weightedMangoldt
  obtain ⟨ε, hε, Hζ⟩ := zeta_near_one
  obtain ⟨Kr, Xr, hKr, _, HR⟩ := LocalUniformity.LongConvolution.integralEstimate Δ hΔ hΔ'
  obtain ⟨Kq, Xq, hKq, _, HQ⟩ := LocalUniformity.LongConvolution.smoothRatio Δ hΔ hΔ'
  obtain ⟨Kp, hKp, Hperron⟩ := LocalUniformity.Perron.truncated_formula
  obtain ⟨Kn, hKn, Hnear⟩ := LocalUniformity.Perron.comparable_weight_bound
  obtain ⟨Xb, Hb⟩ := Filter.eventually_atTop.mp (large_scales (Y := Y) hΔ hε)
  let N := 16 * Kn
  let M := 12 * Real.exp 1 * Cs * Cp ^ 2 / Real.log 2
  let C := Kr + Kp * (N + M) + N + M + Kq
  let X₀ := max 2 (max Xb (max Xr Xq))
  have hM : 0 < M := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); unfold M; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨C, X₀, by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro X w hX hw hw' f hf hm hf1 z hz
  let y := splitPoint Δ X w
  let c := integrationLine X
  let η := shiftLimit y
  let T := truncationHeight X
  let logX := Real.log X
  let d := logX⁻¹
  have hXXb : Xb ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXXr : Xr ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXXq : Xq ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  obtain ⟨hlogX, H⟩ := Hb X hXXb
  obtain ⟨hyY, hylog, hz₁, hzX, hlogz, hM₀, hMz, hT₁, hTz, hd, hd', hη, hη', hε'⟩ :=
    H w z hw hw' hz
  have hy₁ : 1 < y := by
    have hpos : 0 < y := by
      have h : (1 : ℝ) ≤ w := hw
      exact zero_lt_one.trans_le (h.trans (le_max_left _ _))
    by_contra! h
    have := Real.log_nonpos hpos.le h
    linarith
  have hc : c = 1 + d := by simp [c, integrationLine, d, logX, one_div]
  have hpos : 0 < c - 2 * η := by linarith
  have hS (g : ArithmeticSequence) (hg : OneBounded g) (s : ℂ) (hs : 1 - 2 * η ≤ s.re) :
      LSeriesSummable (smoothPart g y) s ∧ ‖smoothSeries g y s‖ ≤ Cs * Real.log y := by
    obtain ⟨hsum, hb⟩ := HS y hyY g hg s hs
    exact ⟨hsum.of_norm, (norm_tsum_le_tsum_norm hsum).trans hb⟩
  have hS' (σ : ℝ) (hs : 1 - 2 * η ≤ σ) :
      LSeriesSummable (smoothPart unitSequence y) (σ : ℂ) ∧
        ‖smoothSeries unitSequence y (σ : ℂ)‖ ≤ Cs * Real.log y :=
    hS unitSequence unit_bounded _ (by rwa [Complex.ofReal_re])
  have hσ : ∀ α u, α ∈ Icc 0 η → u ∈ Icc 0 η → c - α - u ∈ Icc 0 2 := by
    intro α u ha hu
    exact ⟨by linarith [ha.2, hu.2], by linarith [ha.1, hu.1]⟩
  have hn := nearError_le f hf X y z (zero_lt_one.trans hz₁) hη.le (zero_le_one.trans hT₁) hσ
  have hlogT : Real.log (2 * T) ≤ 4 * logX := by
    rw [Real.log_mul (by norm_num) (show T ≠ 0 from (zero_lt_one.trans_le hT₁).ne')]
    change Real.log 2 + Real.log (logX ^ 3) ≤ _
    rw [Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlogX)
    change Real.log logX ≤ logX - 1 at h2
    have h3 : Real.log 2 ≤ 1 := by linarith only [h1]
    norm_num only [Nat.cast_ofNat]
    calc
      _ ≤ 1 + 3 * (logX - 1) := add_le_add h3 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ ≤ _ := by linarith only [hlogX]
  have hnear : integratedError true f X y z ≤ N * (z * logX / T) := by
    refine hn.trans ((mul_le_mul_of_nonneg_left (Hnear T z hT₁ hTz) (by norm_num)).trans ?_)
    calc
      _ ≤ 4 * (Kn * (z / T) * (4 * logX)) := by gcongr
      _ = _ := by dsimp [N]; ring
  have hzf (u : ℝ) (hu : u ∈ Icc 0 η) :
      (c + u - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (c + u)) ≤ 2 :=
    Hζ (c + u) (by linarith [hu.1]) (by linarith [hu.2])
  have hp (u : ℝ) (hu : u ∈ Icc 0 η) :
      ‖roughPolynomial unitSequence X y ((c - u : ℝ) : ℂ)‖ ≤
        3 * Cp * (X / y) ^ u * (d + u)⁻¹ ∧
      ‖roughPolynomial unitSequence X y ((c + u : ℝ) : ℂ)‖ ≤ Cp * (d + u)⁻¹ := by
    simpa only [onLine, Complex.ofReal_zero, zero_mul, add_zero, ← hc] using
      HP unitSequence unit_bounded X y d u hM₀ hd hu.1 (by linarith [hu.2] : d + u ≤ 1 / 2)
  have hfar : integratedError false f X y z ≤ M * (z * logX * Real.log y / T) :=
    farError_le f hf X y z Cs Cp hCs hCp hy₁ hz₁ hzX hM₀ hMz hlogz (zero_lt_one.trans_le hT₁)
      hS' hzf hp
  have hsum := perronIntegrated_le f hf X y z Kp (zero_lt_one.trans hy₁) hz₁.le hzX
    hη.le hT₁ hpos
    (hS f hf _ (by rw [Complex.ofReal_re]; linarith)).1
    (hS' _ (by linarith)).1
    (summable_rough f hf y (c : ℂ) (by rw [Complex.ofReal_re, hc]; linarith))
    (summable_rough unitSequence unit_bounded y (c : ℂ) (by rw [Complex.ofReal_re, hc]; linarith))
    Hperron
  obtain ⟨hR, hR₁, hR₂⟩ := HR X w hXXr hw hw' f hf hm hf1 z hz
  let R := z * Real.log y / logX
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hLpos : 0 < logX := zero_lt_one.trans_le hlogX
  have hsq : logX ≤ logX ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hlogX hLpos.le
  have h₁ : z * logX / T ≤ R := by
    calc
      _ = z / logX ^ 2 := by dsimp [T, truncationHeight, logX]; field_simp
      _ ≤ z / logX := div_le_div_of_nonneg_left (by positivity) hLpos hsq
      _ ≤ R := div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hylog (by positivity : 0 ≤ z)) hLpos.le
  have h₂ : z * logX * Real.log y / T ≤ R := by
    calc
      _ = z * Real.log y / logX ^ 2 := by dsimp [T, truncationHeight, logX]; field_simp
      _ ≤ R := div_le_div_of_nonneg_left (by positivity) hLpos hsq
  change ‖(∑ j ∈ positiveUpTo z, f j) - verticalIntegral f X y z‖ ≤ C * R ∧
    ‖firstRemainder f y z‖ ≤ C * R ∧ ‖secondRemainder f y z‖ ≤ C * R ∧
    integratedError true f X y z ≤ C * (z * logX / T) ∧
    integratedError false f X y z ≤ C * (z * logX * Real.log y / T) ∧ _
  have hC₀ : Kr + Kp * (N + M) ≤ C := by dsimp [C]; linarith only [hN, hM, hKq]
  have hKmul : 0 ≤ Kp * (N + M) := by positivity
  have hCr : Kr ≤ C := by dsimp [C]; linarith only [hKmul, hN, hM, hKq]
  have hCn : N ≤ C := by dsimp [C]; linarith only [hKmul, hKr, hM, hKq]
  have hCm : M ≤ C := by dsimp [C]; linarith only [hKmul, hKr, hN, hKq]
  have hCq : Kq ≤ C := by dsimp [C]; linarith only [hKmul, hKr, hN, hM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hR' : ‖(∑ j ∈ positiveUpTo z, f j) - commonIntegral f y z‖ ≤ Kr * R := by
      rwa [norm_sub_rev]
    calc
      _ ≤ ‖(∑ j ∈ positiveUpTo z, f j) - commonIntegral f y z‖ +
          ‖commonIntegral f y z - verticalIntegral f X y z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          ((∑ j ∈ positiveUpTo z, f j) - commonIntegral f y z)
          (commonIntegral f y z - verticalIntegral f X y z)
      _ ≤ Kr * R + Kp * (N * R + M * R) :=
        add_le_add hR' (hsum.trans (mul_le_mul_of_nonneg_left
          (add_le_add (hnear.trans (mul_le_mul_of_nonneg_left h₁ hN.le))
            (hfar.trans (mul_le_mul_of_nonneg_left h₂ hM.le))) hKp.le))
      _ = (Kr + Kp * (N + M)) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right hC₀ hR₀
  · exact hR₁.trans (mul_le_mul_of_nonneg_right hCr hR₀)
  · exact hR₂.trans (mul_le_mul_of_nonneg_right hCr hR₀)
  · exact hnear.trans (mul_le_mul_of_nonneg_right hCn (by positivity))
  · exact hfar.trans (mul_le_mul_of_nonneg_right hCm (by positivity))
  · intro α u t ha hu
    obtain ⟨hne, hb⟩ := HQ X w hXXq hw hw' f hf hm hf1 α u t ha hu
    exact ⟨hne, hb.trans hCq⟩

end

end LocalUniformity.CommonIntegral
