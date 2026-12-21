import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantDensity

open MeasureTheory
open scoped ContDiff Manifold

namespace Specs.GeoEleven.IsotropyCriteria

open DensityDefs
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Evaluation at the identity coset for tensors, metrics, and densities,
using one smooth quotient and its induced adjoint representation.
The modular comparison uses the right-set convention for any pair of left Haar measures. -/
def invariantTensorsMetricsDensitiesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    ∃ (t : T2Space (G ⧸ H)) (s : SecondCountableTopology (G ⧸ H)) (A B : Submodule ℝ E),
      letI := t
      letI := s
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ (c : ChartedSpace B (G ⧸ H)) (cH : ChartedSpace A H),
        letI := c
        letI := cH
        ∃ (m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H))
          (mH : IsManifold 𝓘(ℝ, A) ∞ H) (lH : LieGroup 𝓘(ℝ, A) ∞ H),
          letI := m
          letI := mH
          letI := lH
          letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
          letI := topologicalGroup_of_lieGroup (G := H) 𝓘(ℝ, A) ∞
          letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
          letI : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace A H
          let Q := G ⧸ H
          let π : G → Q := QuotientGroup.mk
          let J := 𝓘(ℝ, B)
          let o := π 1
          _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, E) J π ∧
          _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
          ∃ (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
            (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
            (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
            (∀ v : E, e (A.mkQ v) = mfderiv 𝓘(ℝ, E) J π 1 v) ∧
            (∀ (h : H) (v : E), ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
            (∀ (h : H) (w : E ⧸ A), e (ρ h w) =
              mfderiv J J (fun x : Q => (h : G) • x) o (e w)) ∧
            (∀ r s, InvariantTensors.Correspondence H r s hs A e ρ) ∧
            InvariantMetrics.MetricCorrespondences H hs A e ρ ∧
            InvariantDensity.Evaluation H hs A e ρ ∧
            ((∃ d : DensityFieldValue (M := Q) J,
              SmoothFieldValue J d ∧ InvariantDensity.IsInvariant H hs d ∧ PositiveFieldValue J d) ↔
              ∀ h : H, |(ρ h).toLinearMap.det| = 1) ∧
            ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)),
              leftHaarValue μG → leftHaarValue μH →
              ((∀ h : H, |(ρ h).toLinearMap.det| = 1) ↔
                ∀ h : H, modularFunction_value μG (h : G) = modularFunction_value μH h)

end Specs.GeoEleven.IsotropyCriteria
