import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RegularConjugation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.WeylIntegration

open CharacterDefs WeylDefs
open C05.Complexification (space)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open _root_.GeoEleven (SmoothEmbedding)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X

/-- Result C06.06, with quotient probability given by the pushforward of Haar
probability and the Jacobian indexed by one character from each opposite pair. -/
def weylIntegrationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G)
    (hT : TorusDefs.IsMaximalTorusValue T),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace T :=
      (show IsClosed (T : Set G) from hT.1.1.isClosed).locallyCompactSpace
    let π : G → G ⧸ T := QuotientGroup.mk
    let q := ConjugationDifferential.conjugationMapValue T hT
    let m := Nat.card (WeylGroupValue T)
    0 < m ∧
    ∃ (A F : Submodule ℝ E) (cR : ChartedSpace F T),
      letI := cR
      ∃ (_ : LieGroup 𝓘(ℝ, F) ∞ T),
        SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) ∧
        (A : Set E) = ClosedDirections.directionsValue (E := E) T ∧
        ∃ (ρ : T →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
          (σ : T →* (space E →ₗ[ℂ] space E)),
          (∀ (t : T) (X : E), ρ t (A.mkQ X) =
            A.mkQ (Adjoint.adjointLinearValue (t : G) X)) ∧
          (∀ (t : T) (z : ℂ) (X : E), σ t (z ⊗ₜ[ℝ] X) =
            z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (t : G) X) ∧
          ∃ R : Finset (SmoothCharacterValue F T),
            (∀ χ, χ ∈ R ↔ χ ≠ 0 ∧ characterWeightSpaceValue σ χ ≠ ⊥) ∧
            (∀ χ ∈ R, -χ ∈ R ∧ -χ ≠ χ) ∧
            (∃ P : Finset (SmoothCharacterValue F T),
              P ⊆ R ∧ ∀ χ ∈ R, χ ∈ P ↔ -χ ∉ P) ∧
            ∀ P : Finset (SmoothCharacterValue F T), P ⊆ R →
              (∀ χ ∈ R, χ ∈ P ↔ -χ ∉ P) →
              let J (t : T) : ℝ := ∏ χ ∈ P, ‖1 - (characterHomValue χ t : ℂ)‖ ^ 2
              (∀ t : T,
                |((LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap).det|
                  = J t) ∧
              ∀ (μG : Measure G) (μT : Measure T),
                leftHaarValue μG → leftHaarValue μT → μG Set.univ = 1 → μT Set.univ = 1 →
                ∀ f : G → ℂ, Continuous f →
                  (∫ x, f x ∂μG) =
                    (m : ℂ)⁻¹ * ∫ y, (∫ t, f (q (y, t)) * (J t : ℂ) ∂μT) ∂(μG.map π) ∧
                  ((∀ g x : G, f (g * x * g⁻¹) = f x) →
                    (∫ x, f x ∂μG) = (m : ℂ)⁻¹ * ∫ t, f (t : G) * (J t : ℂ) ∂μT)

end Specs.GeoEleven.WeylIntegration
