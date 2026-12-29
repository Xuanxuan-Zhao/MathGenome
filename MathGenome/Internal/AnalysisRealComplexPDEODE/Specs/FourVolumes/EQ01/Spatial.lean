import MathGenome.LinearPDE.Topics.P201.Common

/-! EQ01 spatial conventions. Spatial problems take 1 ≤ n. As in P201, the
underlying objects also allow zero-dimensional faces for interval problems.
Use real scalars for the spatial problems of Chapter 2. Complex distributions
are scalar-linear, distinct from the antidual in complex variational problems. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace FourVolumes.EQ01.Spatial.Spec

abbrev SpaceType := P201Specs.SpaceType
abbrev Space : SpaceType := @P201.Space

abbrev DomainType := P201Specs.DomainType
abbrev Domain : DomainType := @P201.Domain

abbrev MultiIndexType := P201Specs.MultiIndexType
abbrev MultiIndex : MultiIndexType := @P201.MultiIndex

abbrev multiPartialType := P201Specs.multiPartialType
abbrev multiPartial : multiPartialType := @P201.multiPartial

abbrev gradientType := P201Specs.gradientType
abbrev gradient : gradientType := @P201.gradient

abbrev laplacianType := P201Specs.laplacianType
abbrev laplacian : laplacianType := @P201.laplacian

abbrev spatialMeasureType := P201Specs.spatialMeasureType
abbrev spatialMeasure : spatialMeasureType := @P201.spatialMeasure

abbrev domainMeasureType := P201Specs.domainMeasureType
abbrev domainMeasure : domainMeasureType := @P201.domainMeasure

abbrev LpType := P201Specs.LpType
abbrev Lp : LpType := @P201.Lp

abbrev TestType := P201Specs.TestType
abbrev Test : TestType := @P201.Test

abbrev DistributionType := P201Specs.DistributionType
abbrev Distribution : DistributionType := @P201.Distribution

abbrev WType := P201Specs.WType
abbrev W : WType := @P201.W

abbrev HType := P201Specs.HType
abbrev H : HType := @P201.H

abbrev H10Type := P201Specs.H10Type
abbrev H10 : H10Type := @P201.H10

abbrev Hminus1Type := P201Specs.Hminus1Type
abbrev Hminus1 : Hminus1Type := @P201.Hminus1

abbrev boundaryMeasureType := P201Specs.boundaryMeasureType
abbrev boundaryMeasure : boundaryMeasureType := @P201.boundaryMeasure

abbrev CompactlyContainedType := {n : ℕ} → Domain n → Domain n → Prop
abbrev CompactlyContained : CompactlyContainedType := fun {n} U Ω =>
  IsCompact (closure (U : Set (Space n))) ∧ closure (U : Set (Space n)) ⊆ (Ω : Set (Space n))

abbrev MemWType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → (Space n → 𝕜) → Prop
abbrev MemW : MemWType := fun {_} {𝕜} _ Ω r p _ u =>
  ∃ v : W 𝕜 Ω r p , u =ᵐ[domainMeasure Ω] ⇑(P102.U4.sobolevUnderlying v)

abbrev MemWLocType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → (Space n → 𝕜) → Prop
abbrev MemWLoc : MemWLocType := fun Ω r p _ u =>
  ∀ U, CompactlyContained U Ω → MemW U r p u

abbrev MemWComponentsType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → {N : ℕ} → (Space n → EuclideanSpace 𝕜 (Fin N)) → Prop
abbrev MemWComponents : MemWComponentsType := fun {_} {_} _ Ω r p _ {_} u =>
  ∀ i, MemW Ω r p (fun x => u x i)

abbrev MemWLocComponentsType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → {N : ℕ} → (Space n → EuclideanSpace 𝕜 (Fin N)) → Prop
abbrev MemWLocComponents : MemWLocComponentsType := fun {_} {_} _ Ω r p _ {_} u =>
  ∀ i, MemWLoc Ω r p (fun x => u x i)

abbrev MemHType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (Space n → 𝕜) → Prop
abbrev MemH : MemHType := fun {_} {𝕜} _ Ω r u =>
  ∃ v : H 𝕜 Ω r , u =ᵐ[domainMeasure Ω] ⇑(P201.hUnderlying Ω r v)

abbrev MemHLocType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (Space n → 𝕜) → Prop
abbrev MemHLoc : MemHLocType := fun Ω r u =>
  ∀ U, CompactlyContained U Ω → MemH U r u

abbrev MemHComponentsType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → {N : ℕ} → (Space n → EuclideanSpace 𝕜 (Fin N)) → Prop
abbrev MemHComponents : MemHComponentsType := fun {_} {_} _ Ω r {_} u =>
  ∀ i, MemH Ω r (fun x => u x i)

abbrev MemHLocComponentsType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → {N : ℕ} → (Space n → EuclideanSpace 𝕜 (Fin N)) → Prop
abbrev MemHLocComponents : MemHLocComponentsType := fun {_} {_} _ Ω r {_} u =>
  ∀ i, MemHLoc Ω r (fun x => u x i)

/-- Only interior derivatives enter. The supplied boundary values of u must agree with its continuous extension. -/
abbrev CkUpToBoundaryType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → (Space n → 𝕜) → Prop
abbrev CkUpToBoundary : CkUpToBoundaryType := fun {n} {𝕜} _ Ω r u =>
  ContDiffOn ℝ r u (Ω : Set (Space n)) ∧
  ContinuousOn u (closure (Ω : Set (Space n))) ∧
  ∀ α : MultiIndex n, α.card ≤ r →
    ∃ g : Space n → 𝕜, ContinuousOn g (closure (Ω : Set (Space n))) ∧
      EqOn g (multiPartial u α) (Ω : Set (Space n))

abbrev CkUpToBoundaryComponentsType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → Domain n → ℕ → {N : ℕ} → (Space n → EuclideanSpace 𝕜 (Fin N)) → Prop
abbrev CkUpToBoundaryComponents : CkUpToBoundaryComponentsType := fun {_} {_} _ Ω r {_} u =>
  ∀ i, CkUpToBoundary Ω r (fun x => u x i)

/-- C02-06 allows arbitrary initial value and requires only terminal vanishing. -/
abbrev InitialTimeTestType := {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → ℝ → (ℝ → V) → Prop
abbrev InitialTimeTest : InitialTimeTestType := fun T φ =>
  ContDiffOn ℝ 1 φ (Icc 0 T) ∧ φ T = 0

/-- Scalar factors for the separated tests of C02-06. -/
abbrev InitialScalarTestType := {𝕜 : Type} → [RCLike 𝕜] → ℝ → (ℝ → 𝕜) → Prop
abbrev InitialScalarTest : InitialScalarTestType := fun T η =>
  ContDiffOn ℝ ∞ η (Icc 0 T) ∧ ∃ a < T, EqOn η 0 (Icc a T)

/-- Smooth compact tests up to the initial line as in C02-09. Support and regularity ignore negative times. -/
abbrev InitialSpaceTimeTestType := {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → ((ℝ × E) → ℝ) → Prop
abbrev InitialSpaceTimeTest : InitialSpaceTimeTestType := fun {E} _ _ φ =>
  ContDiffOn ℝ ∞ φ (Ici 0 ×ˢ (univ : Set E)) ∧
  IsCompact (closure (Function.support φ ∩ (Ici 0 ×ˢ (univ : Set E))))

end FourVolumes.EQ01.Spatial.Spec
