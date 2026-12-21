import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped ContDiff Manifold

namespace Specs.GeoEleven.DenseTorusFlow

/-- Every compact connected abelian real Lie group has a dense exponential
one-parameter subgroup, including in dimension zero. -/
def denseTorusFlowType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T],
    ∃ X : TangentSpace 𝓘(ℝ, E) (1 : T),
      DenseRange (fun t : ℝ => Exponential.expValue (t • X))

end Specs.GeoEleven.DenseTorusFlow
