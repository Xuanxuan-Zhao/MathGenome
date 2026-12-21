import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TorusExtension

/-- Every torus of a compact connected real Lie group is contained in a maximal torus. -/
def exists_maximalTorus_containingType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∀ (S : Subgroup G), TorusDefs.IsTorusValue S →
      ∃ T : Subgroup G, S ≤ T ∧ TorusDefs.IsMaximalTorusValue T

end Specs.GeoEleven.TorusExtension
