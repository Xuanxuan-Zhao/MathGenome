import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0110
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicCriticalityCorners

set_option autoImplicit false

namespace Geo0701.C0110

open P202.FirstVariationData

universe u

private theorem collapsed_variations : Specs.Geo0701.C0110.CollapsedVariations.{u} := by
  intro n kind M inst S g F a
  have hE : variedEnergy g F a a = fun _ => 0 := by
    funext s
    simp [variedEnergy, intervalIntegral.integral_same]
  have hL : variedLength g F a a = fun _ => 0 := by
    funext s
    simp [variedLength, intervalIntegral.integral_same]
  rw [hE, hL]
  exact ⟨hasDerivAt_const 0 0, hasDerivAt_const 0 0⟩

/-- C01.10 and its consequences for finite piecewise variations and minimizers. -/
theorem first_variation : Specs.Geo0701.C0110.FirstVariation.{u} :=
  ⟨P202.Geometry.GeodesicCriticalityCorners.complete_first_variation, collapsed_variations⟩

end Geo0701.C0110
