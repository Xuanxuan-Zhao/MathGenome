import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Complex MeasureTheory
open scoped Real

namespace Specs.JointExpansions.AN15

def shiftedGaussian : Prop :=
  ∀ l : ℝ, 0 < l → ∀ b : ℝ,
    Integrable (fun x : ℝ => exp (-(l : ℂ) * ((x : ℂ)^2 / 2 - I * b * x))) ∧
    (∫ x : ℝ, exp (-(l : ℂ) * ((x : ℂ)^2 / 2 - I * b * x))) =
      ↑(Real.sqrt (2 * π / l) * Real.exp (-l * b^2 / 2))

def shiftedGaussianConnector : Prop :=
  ∀ l : ℝ, 0 < l → ∀ b R : ℝ,
    ‖∫ y in (0 : ℝ)..b, exp (-(l : ℂ) *
      (((R : ℂ) + I * y)^2 / 2 - I * b * (R + I * y))) * I‖ ≤
      |b| * Real.exp (-l * R^2 / 2)

end Specs.JointExpansions.AN15
