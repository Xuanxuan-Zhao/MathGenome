import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitImmersion

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TransitiveOrbit

open _root_.GeoEleven
open SmoothActions

/-- For a smooth transitive left action, the homogeneous quotient by the
stabilizer is equivariantly diffeomorphic to the manifold via the orbit map.
The orbit map on the group is a smooth submersion. -/
def transitiveOrbitType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction.IsPretransitive G M]
    (_ : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M),
    let H := leftStabilizerValue (G := G) x
    let π : G → G ⧸ H := QuotientGroup.mk
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue (G := G) x) ∧
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E,
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ c : ChartedSpace B (G ⧸ H),
        letI := c
        IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
        SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
        ∃ e : Diffeomorph 𝓘(ℝ, B) 𝓘(ℝ, F) (G ⧸ H) M ∞,
          (∀ g : G, e (π g) = g • x) ∧
          ∀ (g : G) (q : G ⧸ H), e (g • q) = g • e q

end Specs.GeoEleven.TransitiveOrbit
