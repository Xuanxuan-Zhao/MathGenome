import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilIntegration

open MeasureTheory Set
open scoped Manifold ContDiff

namespace Specs.GeoEleven.C06.WeilProbability

open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.GeoEleven.C06.WeilIntegration (WeilFormula)
open Specs.GeoEleven.C06.WeilNecessity (IsInvariantRadon)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X :=
  ⟨rfl⟩

/-- The Weil identity against lifted continuous functions determines the
quotient measure when the fiber measure has mass one. -/
def eq_map_of_weilFormulaType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (μG : Measure G) [IsFiniteMeasure μG] (μH : Measure H)
      (ν : Measure (G ⧸ H)) [ν.Regular],
      μH univ = 1 → WeilFormula μG μH ν →
      ν = μG.map (QuotientGroup.mk : G → G ⧸ H)

/-- For compact Lie groups the pushforward of Haar probability is the
invariant Radon probability satisfying Weil's iterated integral formula
for the prescribed Haar probabilities on the group and subgroup. -/
def weilProbabilityType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI := hH
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ (μG : Measure G) (μH : Measure H), leftHaarValue μG → leftHaarValue μH →
      μG univ = 1 → μH univ = 1 →
      let μQ := μG.map (QuotientGroup.mk : G → G ⧸ H)
      IsProbabilityMeasure μQ ∧ IsInvariantRadon μQ ∧ WeilFormula μG μH μQ

end Specs.GeoEleven.C06.WeilProbability
