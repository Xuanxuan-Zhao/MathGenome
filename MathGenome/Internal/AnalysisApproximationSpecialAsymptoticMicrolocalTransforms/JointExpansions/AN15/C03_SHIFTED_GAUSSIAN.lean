import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_COMPLEX_GAUSSIAN
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Complex MeasureTheory
open scoped Real

namespace JointExpansions.AN15

theorem shiftedGaussian :
  ∀ l : ℝ, 0 < l → ∀ b : ℝ,
    Integrable (fun x : ℝ => exp (-(l : ℂ) * ((x : ℂ)^2 / 2 - I * b * x))) ∧
    (∫ x : ℝ, exp (-(l : ℂ) * ((x : ℂ)^2 / 2 - I * b * x))) =
      ↑(Real.sqrt (2 * π / l) * Real.exp (-l * b^2 / 2)) := by
  intro l hl b
  have h := gaussianFourier l (by simpa using hl) (l * b)
  have he (x : ℝ) : exp (-(l : ℂ) * ((x : ℂ)^2 / 2 - I * b * x)) =
      exp (-(l : ℂ) * (x : ℂ)^2 / 2) * exp (I * ↑(l * b : ℝ) * x) := by
    rw [← exp_add, ofReal_mul]
    congr 1
    ring
  simp_rw [he]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [gaussianBranch.2 l hl, Real.sqrt_div' _ hl.le, div_eq_mul_inv (Real.sqrt _),
    ofReal_mul, ofReal_mul, ofReal_mul, ofReal_exp]
  congr 2
  push_cast
  have hn : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
  field_simp

theorem shiftedGaussianConnector :
  ∀ l : ℝ, 0 < l → ∀ b R : ℝ,
    ‖∫ y in (0 : ℝ)..b, exp (-(l : ℂ) *
      (((R : ℂ) + I * y)^2 / 2 - I * b * (R + I * y))) * I‖ ≤
      |b| * Real.exp (-l * R^2 / 2) := by
  intro l hl b R
  rw [mul_comm |b|, show |b| = |b - 0| by simp]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have h : 0 ≤ y * (b - y) := by
    rcases Set.mem_uIoc.mp hy with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_nonneg ha.le (sub_nonneg.mpr hb)
    · exact mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr ha.le)
  rw [norm_mul, norm_I, mul_one, norm_exp, Real.exp_le_exp]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  nlinarith [mul_nonneg hl.le h, mul_nonneg hl.le (sq_nonneg y)]

end JointExpansions.AN15
