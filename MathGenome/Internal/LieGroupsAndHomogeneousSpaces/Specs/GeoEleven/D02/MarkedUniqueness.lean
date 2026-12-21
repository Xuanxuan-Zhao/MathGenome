import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedIntegration
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.MarkedUniqueness

open MarkedIntegration

/-- An equivalence between the marking algebras lifts to a unique smooth group isomorphism
whose identity differential induces that equivalence under the given markings. -/
def existsUnique_liftMarkingEquivType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [SimplyConnectedSpace H]
    {A B : Type*}
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    [LieRing B] [LieAlgebra ℝ B] [FiniteDimensional ℝ B]
    (mG : LieGroupMarkingValue E G A) (mH : LieGroupMarkingValue F H B)
    (a : A ≃ₗ⁅ℝ⁆ B),
    ∃! f : LieGroups.SmoothGroupIsoValue (E := E) (F := F) G H,
      ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
        mH (LieGroups.groupHomDifferentialValue f.val.toMonoidHom v) = a (mG v)

/-- Two simply connected integrations marked by the same algebra have exactly one
marking-preserving smooth group isomorphism. -/
def existsUnique_markedGroupIsoType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [SimplyConnectedSpace H]
    {A : Type*} [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mG : LieGroupMarkingValue E G A) (mH : LieGroupMarkingValue F H A),
    ∃! _ : MarkedGroupIsoValue mG mH, True

end Specs.GeoEleven.MarkedUniqueness
