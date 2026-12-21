import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.VectorGroup

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.AbelianExponential

/-- The exponential of an abelian Lie group takes sums to products. -/
def exp_addType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X Y : TangentSpace 𝓘(ℝ, E) (1 : G),
      Exponential.expValue (X + Y) = Exponential.expValue X * Exponential.expValue Y

attribute [local instance] VectorGroup.chartedSpaceValue

/-- On a connected abelian Lie group the exponential is a smooth surjective
homomorphism from the additive identity tangent space, with discrete kernel. -/
def exists_expHomType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    ∃ f : Multiplicative E →* G,
      (∀ X : TangentSpace 𝓘(ℝ, E) (1 : G), f (Multiplicative.ofAdd (show E from X)) = Exponential.expValue X) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧ Surjective f ∧ DiscreteTopology f.ker

/-- The canonical tangent Lie bracket of an abelian Lie group vanishes. -/
def bracket_eq_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅X, Y⁆ = 0

end Specs.GeoEleven.AbelianExponential
