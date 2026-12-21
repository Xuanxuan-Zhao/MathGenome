import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilLocalProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilNecessity

open MeasureTheory Set
open scoped CompactlySupported ContDiff Manifold

namespace Specs.GeoEleven.C06.WeilIntegration

open Specs.GeoEleven.C06.WeilNecessity (IsInvariantRadon)
open Specs.GeoEleven.C06.WeilTest (IsFiberAverage)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)
open DensityDefs DensityMeasure

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The two scalar versions of the iterated integral. The averages are evaluated
on every representative of each coset by `IsFiberAverage`. -/
def WeilFormula {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (μG : Measure G) (μH : Measure H) (ν : Measure (G ⧸ H)) : Prop :=
  ∃ (T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)) (TC : C_c(G, ℂ) →ₗ[ℂ] C_c(G ⧸ H, ℂ)),
    IsFiberAverage μH T ∧ IsFiberAverage μH TC ∧
    (∀ f : C_c(G, ℝ), (∫ g, f g ∂μG) = ∫ x, T f x ∂ν) ∧
    (∀ f : C_c(G, ℂ), (∫ g, f g ∂μG) = ∫ x, TC f x ∂ν)

/-- Weil's formula on the smooth left coset space for fixed left Haar measures. -/
def weilIntegrationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    letI := hH
    let π : G → G ⧸ H := QuotientGroup.mk
    ∃ (A B : Submodule ℝ E) (cH : ChartedSpace A H) (cQ : ChartedSpace B (G ⧸ H)),
      letI := cH
      letI := cQ
      ∃ (mH : IsManifold 𝓘(ℝ, A) ∞ H) (lH : LieGroup 𝓘(ℝ, A) ∞ H)
        (mQ : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)),
        letI := mH
        letI := lH
        letI := mQ
        letI : LocallyCompactSpace (G ⧸ H) := ChartedSpace.locallyCompactSpace B (G ⧸ H)
        GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
        GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
        ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ G (G ⧸ H) ∧
        ∀ (μG : Measure G) (μH : Measure H), leftHaarValue μG → leftHaarValue μH →
          let modularAgreement := ∀ h : H,
            modularFunction_value μG (h : G) = modularFunction_value μH h
          let invariant := fun ν : Measure (G ⧸ H) => ν ≠ 0 ∧ IsInvariantRadon ν
          let smoothPositive := fun ν : Measure (G ⧸ H) =>
            ∃ d : DensityFieldValue (M := G ⧸ H) 𝓘(ℝ, B),
              SmoothFieldValue 𝓘(ℝ, B) d ∧ PositiveFieldValue 𝓘(ℝ, B) d ∧ IsDensityMeasure d ν
          ((∃ ν, invariant ν) ↔ modularAgreement) ∧
          (modularAgreement → ∃ μQ : Measure (G ⧸ H),
            invariant μQ ∧ smoothPositive μQ ∧ WeilFormula μG μH μQ ∧
            (∀ ν, invariant ν → smoothPositive ν ∧
              ∃ a : ℝ, 0 < a ∧ ν = ENNReal.ofReal a • μQ) ∧
            (∀ ν, invariant ν → WeilFormula μG μH ν → ν = μQ))

end Specs.GeoEleven.C06.WeilIntegration
