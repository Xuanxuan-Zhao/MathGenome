import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Complex
open scoped ComplexConjugate Real
namespace Specs.FourVolumeAnalysis.AN04.LaurentArea

/-- Index zero includes the constant coefficient and contributes zero to the area. -/
def laurentArea_type : Prop :=
  ∀ (g : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ g {z | 1 < ‖z‖} →
    (∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => b n / z ^ n) (g z - z)) →
    ∀ r : ℝ, 1 < r →
    let w := g ∘ circleMap 0 r
    let a := fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2 / r ^ (2 * n)
    Summable a ∧
      (2 * I)⁻¹ * (∫ t in (0 : ℝ)..2 * π, conj (w t) * deriv w t) =
        (↑(π * (r ^ 2 - ∑' n, a n)) : ℂ)

end Specs.FourVolumeAnalysis.AN04.LaurentArea
