import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantDensity

open Function Set MeasureTheory Module
open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.WeilLocalProduct

open DensityDefs DensityMeasure HaarDensity InvariantDensity DensityQuotient
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

section Local
variable {E G F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (H : Subgroup G)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [ChartedSpace K H] [IsManifold 𝓘(ℝ, K) ∞ H] [LieGroup 𝓘(ℝ, K) ∞ H]

local notation "Q" => G ⧸ H
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "L" => 𝓘(ℝ, K)

/-- The product density identity in every smooth section chart, expressed on the
open subset of the ambient product manifold. -/
def SectionProduct
    (hs : ContMDiffSMul I J ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J (π 1))
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (S : ShortExactSequence (TangentSpace L (1 : H)) (TangentSpace I (1 : G))
      (TangentSpace J (π 1)))
    (dG : DensityFieldValue (M := G) I)
    (dQ : DensityFieldValue (M := Q) J) (dH : DensityFieldValue (M := H) L) : Prop :=
  ∀ (U : Set Q) (s : Q → G), IsOpen U → ContMDiffOn J I ∞ s U →
    (∀ x ∈ U, π (s x) = x) →
    ∀ x ∈ U, ∀ h : H,
      let f : Q × H → G := fun z => s z.1 * (z.2 : G)
      ∃ D : TangentSpace (ModelWithCorners.prod J L) (x, h) ≃ₗ[ℝ] TangentSpace I (f (x, h)),
        D.toLinearMap = (mfderiv (ModelWithCorners.prod J L) I f (x, h)).toLinearMap ∧
        (∀ v : TangentSpace J x, S.projection (leftDifferentialValue (f (x, h))⁻¹
          (f (x, h)) (D (v, 0))) =
          e (ρ h⁻¹ (e.symm (actionDifferential H hs (s x)⁻¹ x v)))) ∧
        (∀ v : TangentSpace L h, leftDifferentialValue (f (x, h))⁻¹
          (f (x, h)) (D (0, v)) = S.inclusion (leftDifferentialValue h⁻¹ h v)) ∧
        ∀ {ι : Type} [Fintype ι] (c : Basis ι ℝ (TangentSpace (ModelWithCorners.prod J L) (x, h))),
          (pullbackValue D (dG (f (x, h)))).val c = productValues (dQ x) (dH h) c

end Local

/-- The two fixed Haar measures determine the quotient density by the tangent
sequence at the identity. This normalization gives the local product formula. -/
def localProductSpec : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E, (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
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
        let π : G → G ⧸ H := QuotientGroup.mk
        let I := 𝓘(ℝ, E)
        let J := 𝓘(ℝ, B)
        let L := 𝓘(ℝ, A)
        _root_.GeoEleven.SmoothSubmersion I J π ∧
        _root_.GeoEleven.SmoothEmbedding L I (H.subtype : H → G) ∧
        ∃ (hs : ContMDiffSMul I J ∞ G (G ⧸ H))
          (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J (π 1))
          (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
          (S : ShortExactSequence (TangentSpace L (1 : H)) (TangentSpace I (1 : G))
            (TangentSpace J (π 1))),
          S.inclusion = (mfderiv L I (H.subtype : H → G) 1).toLinearMap ∧
          S.projection = (mfderiv I J π 1).toLinearMap ∧
          (∀ v : E, e (A.mkQ v) = S.projection v) ∧
          (∀ (h : H) (v : E), ρ h (A.mkQ v) =
            A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
          ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)),
            leftHaarValue μG → leftHaarValue μH →
            (∀ h : H, modularFunction_value μG (h : G) = modularFunction_value μH h) →
            (∀ h : H, |(ρ h⁻¹).toLinearMap.det| = 1) ∧
            ∃ (uG : DensityValue (TangentSpace I (1 : G)))
              (uH : DensityValue (TangentSpace L (1 : H)))
              (dQ : DensityFieldValue (M := G ⧸ H) J),
              IsPositiveValue uG ∧ IsPositiveValue uH ∧
              IsDensityMeasure (leftDensityValue uG) μG ∧
              IsDensityMeasure (leftDensityValue uH) μH ∧
              SmoothFieldValue J dQ ∧ IsInvariant H hs dQ ∧ PositiveFieldValue J dQ ∧
              S.IsQuotientDensity uH uG (dQ (π 1)) ∧
              SectionProduct H hs A e ρ S (leftDensityValue uG) dQ (leftDensityValue uH)

end Specs.GeoEleven.WeilLocalProduct
