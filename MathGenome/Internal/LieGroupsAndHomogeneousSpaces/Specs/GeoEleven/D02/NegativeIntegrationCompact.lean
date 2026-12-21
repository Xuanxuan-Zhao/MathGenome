import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.NegativeKillingRicci

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.NegativeIntegrationCompact

/-- Every connected real Lie group whose Lie algebra has negative definite
Killing form is compact. -/
def compact_of_negativeKillingFormType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    (∀ X : 𝔤, X ≠ 0 → killingForm ℝ 𝔤 X X < 0) → CompactSpace G

/-- A connected integration of a finite-dimensional real Lie algebra with
negative definite Killing form is compact. This includes simply connected integrations. -/
def compact_of_negativeKillingForm_integrationType : Prop :=
  ∀ {E G L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    (L ≃ₗ⁅ℝ⁆ 𝔤) → (∀ X : L, X ≠ 0 → killingForm ℝ L X X < 0) → CompactSpace G

end Specs.GeoEleven.D02.NegativeIntegrationCompact
