import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductiveExistence

/-- Every compact subgroup of a finite-dimensional real Lie group admits
a reductive presentation, with invariance under the entire subgroup. -/
def compactSubgroup_reductivePresentationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsCompact (H : Set G) →
    Nonempty (ReductiveDefs.ReductivePresentationValue (E := E) H)

end Specs.GeoEleven.ReductiveExistence
