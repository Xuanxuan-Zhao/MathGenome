import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.InnerProductSpace.l2Space

open Classical Function MeasureTheory
open scoped ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.QuotientRotationSpec

noncomputable section

local notation "R" => ResidueSpecs.profiniteIntValue
local notation "mR" => ResidueSpecs.haarValue
local notation "T" => ResidueSpecs.translateValue 1

/-- Characters of the residue group, with continuity imposed in the spectral statements. -/
abbrev Character := AddChar R Circle

/-- The joint character map realizes the quotient by the common kernel as its image. -/
def characterMap (H : Subgroup Character) (z : R) : H → Circle := fun χ => χ.val z

/-- Equality of the retained-character coordinates is the coset relation of this subgroup. -/
def commonKernel (H : Subgroup Character) : AddSubgroup R :=
  ⨅ χ : H, χ.val.toAddMonoidHom.ker

def rotation (H : Subgroup Character) (u : H → Circle) : H → Circle :=
  fun χ => χ.val (ResidueSpecs.diagonalValue 1) * u χ

def characterMapFibresStatement : Prop :=
  ∀ (H : Subgroup Character) (z w : R),
    characterMap H z = characterMap H w ↔ z - w ∈ commonKernel H

/-- The Fourier basis contains one copy of each continuous residue character. -/
def residueFourierBasisStatement : Prop :=
  ∃ b : HilbertBasis {χ : Character // Continuous χ} ℂ (Lp ℂ 2 mR),
    (∀ χ, (b χ : R → ℂ) =ᵐ[mR] fun z => (χ.val z : ℂ)) ∧
    Injective (fun χ : {χ : Character // Continuous χ} =>
      χ.val (ResidueSpecs.diagonalValue 1)) ∧
    (∀ χ : {χ : Character // Continuous χ},
      ∃ n : ℕ, 0 < n ∧ χ.val (ResidueSpecs.diagonalValue 1) ^ n = 1)

/-- For every invariant field, projection retains exactly its measurable characters,
and their joint values generate the completed field. -/
def residueFactorStatement : Prop :=
  ∀ (G : MeasurableSpace R) (hG : G ≤ MeasurableSpace.pi),
    letI : MeasurableSpace R := MeasurableSpace.pi
    letI : Fact (G ≤ (inferInstance : MeasurableSpace R)) := ⟨hG⟩
    MeasurableSpace.comap T (completedField mR G) = completedField mR G →
    ∃ H : Subgroup Character,
      (∀ χ : Character, χ ∈ H ↔ Continuous χ ∧ Measurable[completedField mR G] χ) ∧
      completedField mR G =
        completedField mR (MeasurableSpace.comap (characterMap H) inferInstance) ∧
      ∀ (χ : Character) (_ : Continuous χ) (f : Lp ℂ 2 mR),
        (f : R → ℂ) =ᵐ[mR] (fun z => (χ z : ℂ)) →
        (lpMeas ℂ ℂ G 2 mR).starProjection f = if χ ∈ H then f else 0

/-- In each residue representation the intrinsic Pinsker field is the quotient
rotation. The two realizations of the factor agree in the joint law. -/
def residueModelPinskerStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (k : R → ProbabilityMeasure E) (joint : ProbabilityMeasure (R × Path E)),
    ModelSpec.isResidueModelJoint k joint →
    let law := ModelSpec.observationLaw joint
    ∃ (H : Subgroup Character) (F : Path E → H → Circle),
      (∀ χ : H, Continuous χ.val) ∧
      Measurable F ∧
      MeasurePreserving F (law : Measure (Path E)) (Measure.map (characterMap H) mR) ∧
      (F ∘ shift =ᵐ[(law : Measure (Path E))] rotation H ∘ F) ∧
      (fun x : R × Path E => F x.2) =ᵐ[(joint : Measure (R × Path E))]
        (fun x => characterMap H x.1) ∧
      IsPinskerField law inferInstance
        (completedField (law : Measure (Path E)) (MeasurableSpace.comap F inferInstance)) ∧
      completedField mR
        (MeasurableSpace.comap (fun z : R => fun h : ℤ => k (ResidueSpecs.translateValue h z))
          inferInstance) =
        completedField mR (MeasurableSpace.comap (characterMap H) inferInstance)

/-- Every ergodic model law has the quotient rotation as its Pinsker factor. -/
def modelPinskerStatement.{u,v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isModelLaw.{u,v} law → ConditionalLawSpec.isErgodicValue law →
    ∃ (k : R → ProbabilityMeasure E) (joint : ProbabilityMeasure (R × Path E))
      (H : Subgroup Character) (F : Path E → H → Circle),
      ModelSpec.isResidueModelJoint k joint ∧ ModelSpec.observationLaw joint = law ∧
      (∀ χ : H, Continuous χ.val) ∧
      Measurable F ∧
      MeasurePreserving F (law : Measure (Path E)) (Measure.map (characterMap H) mR) ∧
      (F ∘ shift =ᵐ[(law : Measure (Path E))] rotation H ∘ F) ∧
      (fun x : R × Path E => F x.2) =ᵐ[(joint : Measure (R × Path E))]
        (fun x => characterMap H x.1) ∧
      IsPinskerField law inferInstance
        (completedField (law : Measure (Path E)) (MeasurableSpace.comap F inferInstance)) ∧
      completedField mR
        (MeasurableSpace.comap (fun z : R => fun h : ℤ => k (ResidueSpecs.translateValue h z))
          inferInstance) =
        completedField mR (MeasurableSpace.comap (characterMap H) inferInstance)

/-- A nonzero eigenfunction in an ergodic system has positive constant modulus. -/
def constantEigenfunctionModulusStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Ω), Ergodic S μ →
    ∀ (lam : ℂ) (f : Lp ℂ 2 μ), f ≠ 0 →
      (∀ᵐ x ∂μ, f (S x) = lam * f x) →
      ‖lam‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, ‖f x‖ = c

/-- The completed field of an eigenfunction is a zero-entropy factor of an ergodic path law. -/
def eigenfunctionZeroEntropyStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (law : ProcessLaw E),
    ConditionalLawSpec.isErgodicValue law →
    ∀ (lam : ℂ) (f : Lp ℂ 2 (law : Measure (Path E))), f ≠ 0 →
      (∀ᵐ x ∂(law : Measure (Path E)), f (shift x) = lam * f x) →
      IsZeroEntropyFactor law inferInstance
        (completedField (law : Measure (Path E))
          (MeasurableSpace.comap (f : Path E → ℂ) inferInstance))

def rootOfUnitySpectrumStatement.{u,v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isModelLaw.{u,v} law → ConditionalLawSpec.isErgodicValue law →
    ∀ lam : ℂ, InvariantDataSpec.isShiftEigenvalue law lam → ∃ n : ℕ, 0 < n ∧ lam ^ n = 1

end

end ArithmeticShiftLaws.QuotientRotationSpec
