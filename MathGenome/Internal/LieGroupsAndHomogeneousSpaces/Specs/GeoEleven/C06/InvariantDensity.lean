import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarModular
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy

open Set MeasureTheory
open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.InvariantDensity

open DensityDefs
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

section Evaluation

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (H : Subgroup G)
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => G ⧸ H
local notation "J" => 𝓘(ℝ, F)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => π 1

/-- Left translation on the homogeneous space. -/
def actionDiffeomorph (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q) (g : G) :
    Diffeomorph J J Q Q ∞ where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- The tangent isomorphism of left translation. -/
noncomputable def actionDifferential (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (g : G) (x : Q) : TangentSpace J x ≃ₗ[ℝ] TangentSpace J (g • x) :=
  ((actionDiffeomorph H hs g).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

def IsInvariant (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q) (d : DensityFieldValue (M := Q) J) : Prop :=
  ∀ (g : G) (x : Q), pullbackValue (actionDifferential H hs g x) (d (g • x)) = d x

/-- Evaluation through the identification of the quotient Lie algebra with the
base tangent space. -/
def Evaluation (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (A : Submodule ℝ E) (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) : Prop :=
  ∃ Φ : {d : DensityFieldValue (M := Q) J // SmoothFieldValue J d ∧ IsInvariant H hs d} ≃
      {u : DensityValue (E ⧸ A) // ∀ h : H, pullbackValue (ρ h) u = u},
    ∀ d, (Φ d).val = pullbackValue e (d.val o) ∧
      (IsPositiveValue (Φ d).val ↔ PositiveFieldValue J d.val)

def evaluationStatement : Prop :=
  ∀ (_hp : GeoEleven.SmoothSubmersion 𝓘(ℝ, E) J π)
    (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (A : Submodule ℝ E) (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
    (∀ (h : H) (w : E ⧸ A), e (ρ h w) =
      mfderiv J J (fun y : Q => (h : G) • y) o (e w)) →
    Evaluation H hs A e ρ

def positive_iff_detStatement : Prop :=
  ∀ (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (A : Submodule ℝ E) (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
    Evaluation H hs A e ρ →
    ((∃ d : DensityFieldValue (M := Q) J,
      SmoothFieldValue J d ∧ IsInvariant H hs d ∧ PositiveFieldValue J d) ↔
      ∀ h : H, |(ρ h).toLinearMap.det| = 1)

end Evaluation

section Modular

variable {E G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [ChartedSpace U H] [IsManifold 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, U) ∞ H]

local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The modular comparison for the exact sequence given by the differential
of the subgroup inclusion and its tangent quotient. -/
def modular_quotientStatement : Prop :=
  letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  letI := topologicalGroup_of_lieGroup (G := H) 𝓘(ℝ, U) ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  letI : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace U H
  ∀ (A : Submodule ℝ E) (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
    GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (H.subtype : H → G) →
    LinearMap.range (LieGroups.groupHomDifferentialValue (E := U) (F := E) H.subtype).toLinearMap = A →
    (∀ (h : H) (v : E), ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) →
    ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)),
      leftHaarValue μG → leftHaarValue μH →
      (∀ h : H, modularFunction_value μG (h : G) / modularFunction_value μH h =
        |(ρ h⁻¹).toLinearMap.det|) ∧
      ((∀ h : H, |(ρ h).toLinearMap.det| = 1) ↔
        ∀ h : H, modularFunction_value μG (h : G) = modularFunction_value μH h)

/-- The correspondence and criterion for the actual smooth quotient of every
closed subgroup, with its tangent quotient and embedded Lie group structure. -/
def homogeneous_densitySpec : Prop :=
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
        let J := 𝓘(ℝ, B)
        GeoEleven.SmoothSubmersion 𝓘(ℝ, E) J π ∧
        GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
        ∃ (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G (G ⧸ H))
          (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J (π 1))
          (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
          (∀ v : E, e (A.mkQ v) = mfderiv 𝓘(ℝ, E) J π 1 v) ∧
          (∀ (h : H) (v : E), ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
          Evaluation H hs A e ρ ∧
          ((∃ d : DensityFieldValue (M := G ⧸ H) J,
            SmoothFieldValue J d ∧ IsInvariant H hs d ∧ PositiveFieldValue J d) ↔
            ∀ h : H, |(ρ h).toLinearMap.det| = 1) ∧
          ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)),
            leftHaarValue μG → leftHaarValue μH →
            (∀ h : H, modularFunction_value μG (h : G) / modularFunction_value μH h =
              |(ρ h⁻¹).toLinearMap.det|) ∧
            ((∃ d : DensityFieldValue (M := G ⧸ H) J,
              SmoothFieldValue J d ∧ IsInvariant H hs d ∧ PositiveFieldValue J d) ↔
              ∀ h : H, modularFunction_value μG (h : G) = modularFunction_value μH h)

end Modular

def evaluationSpec : Prop :=
  ∀ {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (H : Subgroup G)
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    evaluationStatement (E := E) (F := F) H

def positive_iff_detSpec : Prop :=
  ∀ {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (H : Subgroup G)
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    positive_iff_detStatement (E := E) (F := F) H

def modular_quotientSpec : Prop :=
  ∀ {E G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [ChartedSpace U H] [IsManifold 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, U) ∞ H],
    modular_quotientStatement (E := E) (U := U) H

end Specs.GeoEleven.InvariantDensity
