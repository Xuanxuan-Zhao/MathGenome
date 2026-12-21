import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups

open scoped ContDiff Manifold

namespace Specs.GeoEleven.NoSmallSubgroups

/-- Every finite-dimensional real Lie group has an open identity neighborhood
whose only contained subgroup is the trivial subgroup. -/
def exists_open_noSmallSubgroupsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

end Specs.GeoEleven.NoSmallSubgroups
