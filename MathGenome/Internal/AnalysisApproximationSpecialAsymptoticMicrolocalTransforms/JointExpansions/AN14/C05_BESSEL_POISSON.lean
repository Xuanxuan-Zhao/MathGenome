import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_BESSEL_POISSON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BETA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Complex MeasureTheory Set Filter
namespace JointExpansions.AN14
open intervalIntegral

private def wt (ν : ℂ) (t : ℝ) : ℂ := (1 - (t : ℂ)^2)^(ν - 1/2)
private def mom (ν : ℂ) (n : ℕ) (t : ℝ) := (t : ℂ)^n * wt ν t

private lemma posB {ν : ℂ} (h : -1/2 < ν.re) : 0 < (ν + 1/2).re := by
  simp; linarith

private lemma posA (k : ℕ) : 0 < ((k : ℂ) + 1/2).re := by
  simp; positivity

private lemma halfMoment (ν : ℂ) (h : -1/2 < ν.re) (k : ℕ) :
    IntervalIntegrable (mom ν (2*k)) volume 0 1 ∧
    2 * (∫ t in (0:ℝ)..1, mom ν (2*k) t) = betaIntegral (k + 1/2) (ν + 1/2) := by
  let g := fun s : ℝ => (s : ℂ)^((k : ℂ) + 1/2 - 1) * (1 - (s : ℂ))^(ν + 1/2 - 1)
  have hc : ContinuousOn (fun t : ℝ => t^2) (uIcc 0 1) := by fun_prop
  have hd : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1),
      HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    intro t _
    simpa using! (hasDerivAt_id' t).pow 2
  have hn : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1), 0 ≤ 2*t := by
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact fun t ht => mul_nonneg (by norm_num) ht.1.le
  have he : EqOn (fun t : ℝ => (2*t) • g (t^2)) (fun t => 2 * mom ν (2*k) t)
      (uIoo 0 1) := by
    intro t ht
    have ht0 : 0 < t := by simpa [uIoo] using (show min (0:ℝ) 1 < t from ht.1)
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hp := cpow_mul_ofReal_nonneg ht0.le (2:ℝ) ((k:ℂ) + 1/2 - 1)
    rw [Real.rpow_two, ofReal_ofNat, ofReal_pow] at hp
    simp only [g, mom, wt, real_smul, ofReal_mul, ofReal_ofNat, ofReal_pow, ← hp,
      show ν + 1/2 - 1 = ν - 1/2 by ring]
    rw [show 2 * ((k:ℂ) + 1/2 - 1) = ↑(2*k : ℕ) + (-1:ℂ) by push_cast; ring,
      cpow_add _ _ ht', cpow_natCast, cpow_neg_one]
    field_simp
  have hi := integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hc hd hn
  have hs := integral_deriv_smul_comp_of_deriv_nonneg (g := g) hc hd hn
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), one_pow] at hi hs
  rw [intervalIntegrable_congr_uIoo he] at hi
  rw [integral_congr_uIoo he, intervalIntegral.integral_const_mul] at hs
  have hi' := (hi.mpr (beta_integral _ _ (posA k) (posB h)).1).const_mul (2:ℂ)⁻¹
  exact ⟨by simpa [← mul_assoc] using hi', hs⟩

theorem poisson_even_moment : Specs.poisson_even_moment := by
  intro ν h k
  obtain ⟨hi, hs⟩ := halfMoment ν h k
  have he : (fun t => mom ν (2*k) (-t)) = mom ν (2*k) := by
    ext t : 1
    simp [mom, wt, pow_mul]
  have hl := (IntervalIntegrable.iff_comp_neg (f := mom ν (2*k)) (a := 0) (b := 1)).mp hi
  rw [he, neg_zero] at hl
  have hh := integral_comp_neg (a := 0) (b := 1) (mom ν (2*k))
  rw [he, neg_zero] at hh
  change (∫ t in (-1:ℝ)..1, mom ν (2*k) t) = _
  rw [← integral_add_adjacent_intervals hl.symm hi, ← hh, ← two_mul, hs]

private lemma weightInt (ν : ℂ) (h : -1/2 < ν.re) :
    IntervalIntegrable (wt ν) volume (-1) 1 := by
  have hi : IntervalIntegrable (wt ν) volume 0 1 := by
    simpa [show mom ν 0 = wt ν by funext t; simp [mom]] using (halfMoment ν h 0).1
  have hl := (IntervalIntegrable.iff_comp_neg (f := wt ν) (a := 0) (b := 1)).mp hi
  have he : (fun t => wt ν (-t)) = wt ν := by funext t; simp [wt]
  rw [he, neg_zero] at hl
  exact hl.symm.trans hi

private lemma oddMoment (ν : ℂ) (k : ℕ) :
    (∫ t in (-1:ℝ)..1, mom ν (2*k+1) t) = 0 := by
  have he : (fun t => mom ν (2*k+1) (-t)) = fun t => -mom ν (2*k+1) t := by
    funext t
    simp [mom, wt, pow_succ, pow_mul]
  have hh := integral_comp_neg (a := -1) (b := 1) (mom ν (2*k+1))
  rw [he, neg_neg, intervalIntegral.integral_neg] at hh
  exact neg_eq_self.mp hh

private lemma expIntegral (w ν : ℂ) (h : -1/2 < ν.re) :
    HasSum (fun n : ℕ => w^n / n.factorial * ∫ t in (-1:ℝ)..1, mom ν n t)
      (∫ t in (-1:ℝ)..1, exp (w*t) * wt ν t) := by
  have hi := weightInt ν h
  have hs := NormedSpace.expSeries_div_summable ‖w‖
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => ‖w‖^n / n.factorial * ‖wt ν t‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact ((hi.continuousOn_mul (g := fun t : ℝ => (t:ℂ)^n) (by fun_prop)).const_mul
      (w^n / n.factorial)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have ht' : ‖(t:ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨ht.1.le, ht.2⟩
    simp only [mom, norm_mul, norm_div, norm_pow, norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht')) (by positivity)
  · exact Eventually.of_forall fun t _ => hs.mul_right _
  · simp_rw [tsum_mul_right]
    exact hi.norm.const_mul _
  · refine Eventually.of_forall fun t _ => ?_
    rw [Complex.exp_eq_exp_ℂ]
    convert (NormedSpace.expSeries_div_hasSum_exp (w*t)).mul_right (wt ν t) using 1
    funext n
    simp only [mom, mul_pow]
    ring

private lemma gammaHalf (k : ℕ) :
    Gamma (k + 1/2) = (2*k).factorial / (2:ℂ)^(2*k) * ↑(Real.sqrt Real.pi) / k.factorial := by
  have hg := Gamma_mul_Gamma_add_half (k + 1/2)
  rw [show (k:ℂ) + 1/2 + 1/2 = k + 1 by ring, Gamma_nat_eq_factorial,
    show 2 * ((k:ℂ) + 1/2) = ↑(2*k : ℕ) + 1 by push_cast; ring, Gamma_nat_eq_factorial,
    show (1:ℂ) - (↑(2*k : ℕ) + 1) = -↑(2*k : ℕ) by ring, cpow_neg, cpow_natCast] at hg
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), hg, div_eq_mul_inv]

private lemma coeffPoisson (ν z w s : ℂ) (h : -1/2 < ν.re) (hz : z ∈ slitPlane)
    (hw : w^2 = s * z^2) (k : ℕ) :
    (z/2)^ν / (↑(Real.sqrt Real.pi) * Gamma (ν + 1/2)) *
      (w^(2*k) / (2*k).factorial * betaIntegral (k + 1/2) (ν + 1/2)) =
      cylinderTerm s ν k z := by
  have hg := Gamma_ne_zero_of_re_pos (posB h)
  have hp : (↑(Real.sqrt Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha : 0 < ((k:ℂ) + ν + 1).re := by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd := Gamma_ne_zero_of_re_pos ha
  have hf : ((2*k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg' : Gamma ((2 * ν + 1) / 2) ≠ 0 := by
    rw [show (2 * ν + 1) / 2 = ν + 1/2 by ring]
    exact hg
  rw [beta_continuation.1 _ _ (posA k) (posB h), gammaHalf,
    show (k:ℂ) + 1/2 + (ν + 1/2) = k + ν + 1 by ring, cylinderTerm,
    cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_natCast,
    div_pow, pow_mul w, hw, mul_pow, ← pow_mul z]
  field_simp <;> field_simp

private lemma poissonSum (ν z w s y : ℂ) (h : -1/2 < ν.re) (hz : z ∈ slitPlane)
    (hw : w^2 = s * z^2) (hy : HasSum (fun k => cylinderTerm s ν k z) y) :
    y = (z/2)^ν / (↑(Real.sqrt Real.pi) * Gamma (ν + 1/2)) *
      (∫ t in (-1:ℝ)..1, exp (w*t) * wt ν t) := by
  let c := (z/2)^ν / (↑(Real.sqrt Real.pi) * Gamma (ν + 1/2))
  apply HasSum.unique _ ((expIntegral w ν h).mul_left c)
  rw [← add_zero y]
  apply HasSum.even_add_odd
  · convert hy using 1
    funext k
    have he : (∫ t in (-1:ℝ)..1, mom ν (2*k) t) =
        betaIntegral (k + 1/2) (ν + 1/2) := poisson_even_moment ν h k
    rw [he]
    exact coeffPoisson ν z w s h hz hw k
  · simp only [oddMoment, mul_zero]
    exact hasSum_zero

theorem bessel_poisson : Specs.bessel_poisson := by
  intro ν z h hz
  obtain ⟨hj, hi⟩ := first_series ν z hz
  have hw := weightInt ν h
  exact ⟨hw.continuousOn_mul (g := fun t : ℝ => exp (I*z*t)) (by fun_prop),
    hw.continuousOn_mul (g := fun t : ℝ => exp (z*t)) (by fun_prop),
    poissonSum ν z (I*z) (-1) _ h hz (by rw [mul_pow, I_sq]) hj,
    poissonSum ν z z 1 _ h hz (by rw [one_mul]) hi⟩

end JointExpansions.AN14
