import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactExpOnto

/-- The Lie group exponential of a compact connected real Lie group is onto. -/
def exp_surjectiveType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [ConnectedSpace G],
    Function.Surjective
      (Exponential.expValue : TangentSpace 𝓘(ℝ, E) (1 : G) → G)

end Specs.GeoEleven.CompactExpOnto
