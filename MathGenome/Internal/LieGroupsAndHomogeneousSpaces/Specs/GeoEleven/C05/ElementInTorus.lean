import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusExtension

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ElementInTorus

/-- Every element of a compact connected real Lie group belongs to a torus. -/
def exists_torus_containing_elementType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∀ g : G, ∃ T : Subgroup G, TorusDefs.IsTorusValue T ∧ g ∈ T

/-- Every element of a compact connected real Lie group belongs to a maximal torus. -/
def exists_maximalTorus_containing_elementType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∀ g : G, ∃ T : Subgroup G, TorusDefs.IsMaximalTorusValue T ∧ g ∈ T

end Specs.GeoEleven.ElementInTorus
