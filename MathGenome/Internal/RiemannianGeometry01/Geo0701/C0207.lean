import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0207
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SecondVariation

set_option autoImplicit false

namespace Geo0701.C0207

open P202.FirstVariationData P202.SecondVariationData

universe u

theorem collapsed : Geo0701Specs.C0207.collapsedType.{u} := by
  intro n M _ S g C R F a
  have henergy : variedEnergy g F a a = fun _ => 0 := by
    funext s
    simp [variedEnergy]
  refine ⟨?_, ?_, ?_⟩
  · have hfirst : deriv (variedEnergy g F a a) = fun _ => 0 := by
      rw [henergy]
      funext s
      exact (hasDerivAt_const s (0 : ℝ)).deriv
    rw [hfirst]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simp [indexForm]
  · simp [accelerationBoundary]

theorem smooth : Geo0701Specs.C0207.smoothType.{u} := by
  intro n M _ S g C hC R hR F ε a b hε hab hF hgeo
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact P202.Geometry.SecondVariation.second_variation_energy
      g C hC R hR F ε a b hε hlt hF hgeo
  · obtain ⟨hderiv, hindex, hboundary⟩ := collapsed g C R F a
    simpa only [hindex, hboundary, add_zero] using hderiv

theorem fixed_endpoint_boundary : Geo0701Specs.C0207.fixedEndpointsType.{u} :=
  P202.Geometry.SecondVariation.fixed_endpoint_boundary

theorem piecewise : Geo0701Specs.C0207.piecewiseType.{u} :=
  P202.Geometry.SecondVariation.piecewise_second_variation_energy

end Geo0701.C0207
