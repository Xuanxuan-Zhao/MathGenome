import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace Specs.JointExpansions.AN16

def verticalIntegralType := ℝ → (ℂ → ℂ) → ℂ

/-- AN16-C02-02. On the upward line, ds = i dτ cancels the i in 1/(2πi).
Absolute convergence means integrability of the displayed integrand on ℝ. -/
def verticalIntegral (c : ℝ) (H : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ τ : ℝ, H ((c : ℂ) + Complex.I * τ)

def truncatedVerticalIntegralType := ℝ → ℝ → (ℂ → ℂ) → ℂ

/-- Symmetric cutoff |τ| ≤ R, as used in AN16-C02-03 and AN16-C02-04. -/
def truncatedVerticalIntegral (c R : ℝ) (H : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ τ in Set.Icc (-R) R, H ((c : ℂ) + Complex.I * τ)

end Specs.JointExpansions.AN16
