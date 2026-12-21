import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitTypes
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open scoped ContDiff Manifold

namespace Specs.GeoEleven.LocalFiniteness

open SmoothActions OrbitTypes

/-- Both the connected orbit-type components in the orbit space and their full
inverse images form locally finite families. -/
def orbitStrata_locallyFiniteType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M →
    LocallyFinite (fun S : quotientOrbitStrataValue G M => (S : Set (LeftOrbitSpaceValue G M))) ∧
    LocallyFinite (fun S : orbitStrataValue G M => (S : Set M))

end Specs.GeoEleven.LocalFiniteness
