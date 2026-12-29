import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

noncomputable section
open Complex
open scoped Real
open MeasureTheory
namespace JointExpansions.AN15

private def coeff (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((-(w/2))^p.1 / p.1.factorial) * ((w/2)^p.2 / p.2.factorial)

private def major (r : ℝ) (p : ℕ × ℕ) :=
  (r^p.1 / p.1.factorial) * (r^p.2 / p.2.factorial)

private lemma major_sum {r : ℝ} (hr : 0 ≤ r) : Summable (major r) := by
  have h := Real.summable_pow_div_factorial r
  exact h.mul_of_nonneg h (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)

private lemma coeff_norm (w : ℂ) (p : ℕ × ℕ) : ‖coeff w p‖ = major ‖w / 2‖ p := by
  simp [coeff, major, norm_pow]

private lemma diag (w : ℂ) (n k : ℕ) : coeff w (k, n+k) = besselTerm n k w := by
  unfold coeff besselTerm
  dsimp
  rw [neg_eq_neg_one_mul (w/2), mul_pow, div_mul_div_comm,
    show n + 2*k = k + (n+k) by omega, pow_add]
  ring

theorem besselJ_uniform (n : ℕ) (R : ℝ) :
    HasSumUniformlyOn (besselTerm n) (besselJ n) {w : ℂ | ‖w‖ ≤ R} := by
  refine HasSumUniformlyOn.of_norm_le_summable
    ((major_sum (abs_nonneg R)).comp_injective (i := fun k => (k,n+k))
      (fun a b h => congrArg Prod.fst h)) ?_
  intro k w hw
  have h : ‖w / 2‖ ≤ |R| := by
    rw [norm_div, norm_ofNat]
    change ‖w‖ ≤ R at hw
    linarith [le_abs_self R, norm_nonneg w]
  rw [← diag, coeff_norm]
  simp only [Function.comp_apply, major]
  gcongr

private def wave (m : ℤ) (t : ℝ) := exp (m * I * (t : ℂ))

private lemma wave_norm (m : ℤ) (t : ℝ) : ‖wave m t‖ = 1 := by
  simp [wave, norm_exp, mul_re]

private def mode (n : ℕ) (p : ℕ × ℕ) : ℤ := (n : ℤ) + p.1 - p.2

private lemma series (z : ℂ) : HasSum (fun k : ℕ => z^k / k.factorial) (exp z) := by
  rw [exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma expansion (n : ℕ) (w : ℂ) (t : ℝ) :
    HasSum (fun p => coeff w p * wave (mode n p) t)
      (exp (I * (n * (t : ℂ) - w * Real.sin t))) := by
  let a := -(w/2) * exp (t * I)
  let b := w/2 * exp (-(t : ℂ) * I)
  have ha : ‖a‖ = ‖w/2‖ := by simp [a, norm_exp_ofReal_mul_I]
  have hb : ‖b‖ = ‖w/2‖ := by simp [b, norm_exp, mul_re]
  have hs : Summable (fun p : ℕ × ℕ =>
      a^p.1 / p.1.factorial * (b^p.2 / p.2.factorial)) := by
    apply (major_sum (norm_nonneg (w/2))).of_norm_bounded
    intro p
    simp [norm_pow, ha, hb, major]
  have hh := ((series a).mul (series b) hs).mul_left (exp (n * ((t : ℂ) * I)))
  have e : I * (n * (t : ℂ) - w * Real.sin t) =
      n * ((t : ℂ) * I) + (a + b) := by
    rw [ofReal_sin, Complex.sin]
    dsimp [a,b]
    linear_combination (-w * (exp (-(t : ℂ) * I) - exp (t * I)) / 2) * I_sq
  rw [e, exp_add, exp_add]
  refine hh.congr_fun ?_
  rintro ⟨k,l⟩
  simp only [a,b, coeff, wave, mode, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    mul_pow, ← exp_nat_mul]
  rw [show ((n : ℂ) + k - l) * I * t =
      n * ((t : ℂ) * I) + (k * ((t : ℂ) * I) + l * (-(t : ℂ) * I)) by ring,
      exp_add, exp_add]
  ring

private lemma wave_integral (m : ℤ) :
    (∫ t : ℝ in -π..π, wave m t) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split
  next h =>
    subst m
    simp [wave, intervalIntegral.integral_const, real_smul]
    ring
  next h =>
    unfold wave
    rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr h) I_ne_zero)]
    have e : exp (m * I * (π : ℂ)) = exp (m * I * ((-π : ℝ) : ℂ)) := by
      rw [← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ofReal_neg,
        show m * I * (π : ℂ) - m * I * -(π : ℂ) = m * (2 * (π : ℂ) * I) by ring,
        exp_int_mul_two_pi_mul_I]
    rw [e, sub_self, zero_div]

private lemma integrated (n : ℕ) (w : ℂ) :
    HasSum (fun p => ∫ t : ℝ in -π..π, coeff w p * wave (mode n p) t)
      (∫ t : ℝ in -π..π, exp (I * (n * (t : ℂ) - w * Real.sin t))) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun p t => coeff w p * wave (mode n p) t)
    (fun p _ => major ‖w/2‖ p) ?_ ?_ ?_ ?_ ?_
  · intro p
    apply Continuous.aestronglyMeasurable
    unfold wave
    fun_prop
  · intro p
    exact Filter.Eventually.of_forall fun t _ => by simp [wave_norm, coeff_norm]
  · exact Filter.Eventually.of_forall fun _ _ => major_sum (norm_nonneg _)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ => expansion n w t

theorem besselJ_circle (n : ℕ) (w : ℂ) :
    besselJ n w = (2 * (π : ℂ))⁻¹ *
      ∫ t : ℝ in -π..π, exp (I * (n * (t : ℂ) - w * Real.sin t)) := by
  have h := integrated n w
  rw [← h.tsum_eq, h.summable.tsum_prod]
  simp_rw [intervalIntegral.integral_const_mul, wave_integral]
  have inner (k : ℕ) :
      (∑' l : ℕ, coeff w (k,l) * (if mode n (k,l) = 0 then 2 * (π : ℂ) else 0)) =
        besselTerm n k w * (2 * (π : ℂ)) := by
    rw [tsum_eq_single (n+k)]
    · simp [diag, mode]
    · intro l hl
      have hm : mode n (k,l) ≠ 0 := by unfold mode; dsimp; omega
      simp [hm]
  simp_rw [inner]
  rw [tsum_mul_right, mul_comm (∑' k, besselTerm n k w), ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (show (2 : ℝ) * π ≠ 0 by positivity)), one_mul]
  rfl

theorem besselJ_cosine (x : ℝ) :
    besselJ 0 x = (2 * (π : ℂ))⁻¹ *
      ∫ t : ℝ in -π..π, exp (I * x * Real.cos t) := by
  let f (t : ℝ) := exp (I * x * Real.cos t)
  have hp : Function.Periodic f (2 * π) := fun t => by unfold f; rw [Real.cos_add_two_pi]
  have e (t : ℝ) :
      exp (I * ((↑(0 : ℕ) : ℂ) * t - x * (Real.sin t : ℂ))) = f (t + π / 2) := by
    unfold f
    rw [Real.cos_add_pi_div_two]
    simp [mul_assoc]
  rw [besselJ_circle]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_right f]
  have h := hp.intervalIntegral_add_eq (-π + π / 2) (-π)
  rw [show -π + π / 2 + 2 * π = π + π / 2 by ring, show -π + 2 * π = π by ring] at h
  rw [h]

end JointExpansions.AN15
