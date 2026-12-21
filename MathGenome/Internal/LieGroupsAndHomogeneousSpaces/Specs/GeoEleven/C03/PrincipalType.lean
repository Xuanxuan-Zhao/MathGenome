import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.LocalPrincipal

open scoped ContDiff Manifold

namespace Specs.GeoEleven.PrincipalType

open SmoothActions LocalPrincipal

/-- C03.08, the principal orbit type theorem for proper smooth left actions. -/
def principalOrbitType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M →
    ConnectedSpace (LeftOrbitSpaceValue G M) →
    PrincipalOrbitConclusion (G := G) (M := M)

end Specs.GeoEleven.PrincipalType
