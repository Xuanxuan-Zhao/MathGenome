import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace Specs.YeChenExp.PuncturedArea

open Set MeasureTheory Base Geometry

/-- Total curvature `-1` hyperbolic area of a plane with finitely many punctures. -/
def puncturedPlane_area_type : Prop :=
  ∀ (Z : Finset ℂ), 2 ≤ Z.card →
    (∫⁻ z in (Z : Set ℂ)ᶜ, hyperbolicAreaDensity (Z : Set ℂ)ᶜ z ∂planeArea) =
      ENNReal.ofReal (2 * Real.pi * ((Z.card : ℝ) - 1))

/-- The change in total area on inserting a new finite puncture. -/
def puncturedPlane_area_insert_type : Prop := by
  classical
  exact ∀ (Z : Finset ℂ) (p : ℂ), 2 ≤ Z.card → p ∉ Z →
    (∫⁻ z in (↑(insert p Z) : Set ℂ)ᶜ,
        hyperbolicAreaDensity (↑(insert p Z) : Set ℂ)ᶜ z ∂planeArea) =
      (∫⁻ z in (Z : Set ℂ)ᶜ, hyperbolicAreaDensity (Z : Set ℂ)ᶜ z ∂planeArea) +
        ENNReal.ofReal (2 * Real.pi)

end Specs.YeChenExp.PuncturedArea
