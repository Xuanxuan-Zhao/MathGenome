import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0602
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussCodazziRicci

set_option autoImplicit false

namespace Geo0701.C0602

universe u

theorem curvature_equations : Specs.C0602.curvatureEquations.{u} :=
  P202.Geometry.GaussCodazziRicci.curvature_equations

theorem pullback_equations : Specs.C0602.pullbackEquations.{u} :=
  P202.Geometry.GaussCodazziRicci.equations

theorem isometric_immersion : Specs.C0602.isometricImmersion.{u} := by
  intro n m a b M N _ _ S T g h F i hi
  obtain ⟨C, hC, _⟩ := P202.Geometry.LeviCivita.exists_unique g
  obtain ⟨K, hK, _⟩ := P202.Geometry.LeviCivita.exists_unique h
  obtain ⟨R₀, hR₀, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique C
  obtain ⟨R, hR, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique K
  exact ⟨C, K, R₀, R, hC, hK, hR₀, hR,
    curvature_equations g h F i hi C K hC hK R₀ R hR₀ hR _⟩

end Geo0701.C0602
