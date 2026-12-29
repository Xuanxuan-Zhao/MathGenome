import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter MeasureTheory Complex Set Topology

namespace Specs.JointExpansions.AN16

/-- The Dini condition alone suffices for the two prescribed values. -/
def diniInverse : Prop :=
  ∀ (g : ℝ → ℂ) (u : ℝ) (a b : ℂ) (δ : ℝ), Integrable g → 0 < δ →
    IntegrableOn (fun v => (‖g (u - v) - a‖ + ‖g (u + v) - b‖) / v) (Ioc 0 δ) →
    Tendsto (fun R : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
      ∫ ξ in -R..R, exp (I * ↑(u * ξ)) *
        ∫ x : ℝ, exp (-I * ↑(x * ξ)) * g x) atTop (𝓝 ((a + b) / 2))

end Specs.JointExpansions.AN16
