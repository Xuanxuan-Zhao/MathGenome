import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteTestNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteTestSufficiency
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteInvariant

open MeasureTheory

namespace ComplexShiftLimits.QuotientSpec

open ShiftSpec (Path shift Positive Phase)
open ResidueSpec (ModelCharacter)
open PhaseModelSpec (PhaseModelData phaseModelRootOrder)
open ComplexModelSpec ComplexAsMaskSpec RadialSpec AbstractMaskSpec TopLawSpec
open CosetTestSpec FiniteTestNecessitySpec
open ErgodicComponents.Specs (GeneratesInvariant)

noncomputable section

/-- The powered leading laws in the arithmetic comparison, with the
source top laws retained when the noise representatives are aligned. -/
def TopPowerAgreement (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase)
    (s₁ s₂ : PhaseModel) : Prop :=
  let Ξ := comparisonPhases B s₁.degree χ₁ χ₂ w₁ w₂
  let m := ambiguityOrder B s₁.degree χ₁ w₁
  ∃ ξ ∈ Ξ, (complexTopLaw s₂).map (fun t => t ^ m) =
    (complexTopLaw s₁).map (fun t => ξ ^ m * t ^ m)

/-- Point noise is the fixed-branch representative. Rotating the moving
noise to a common representative preserves its source leading law. -/
def PhaseAgreement (B : Set Nat.Primes) (p₁ p₂ : PhaseModelData) : Prop :=
  phaseModelRootOrder p₁ = phaseModelRootOrder p₂ ∧
  match sourceData p₁, sourceData p₂ with
  | none, none => True
  | some (χ₁, w₁, s₁, ν₁), some (χ₂, w₂, s₂, ν₂) =>
    (∃ v : Circle, ν₂ = NoiseSpec.rotateLaw v ν₁) ∧
    s₁.degree = s₂.degree ∧
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) ∧
    TopPowerAgreement B χ₁ χ₂ w₁ w₂ s₁ s₂
  | _, _ => False

def ModelsAgree : ComplexModelData → ComplexModelData → Prop
  | .zero, .zero => True
  | .nonzero B₁ a₁ ℓ₁ p₁, .nonzero B₂ a₂ ℓ₂ p₂ =>
    (∃ hB : B₁ = B₂, (hB ▸ a₁) = a₂ ∧ ℓ₁ = ℓ₂) ∧ PhaseAgreement B₁ p₁ p₂
  | _, _ => False

def equalityOfLawsStatement : Prop :=
  ∀ c₁ c₂ : ComplexModelData,
    IsAdmissibleComplexModel c₁ → IsAdmissibleComplexModel c₂ →
    (complexModelLaw c₁ = complexModelLaw c₂ ↔ ModelsAgree c₁ c₂)

def anyRepresentativeStatement : Prop :=
  ∀ (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (s₁ s₂ : PhaseModel),
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) →
    (TopPowerAgreement B χ₁ χ₂ w₁ w₂ s₁ s₂ ↔
      let Ξ := comparisonPhases B s₁.degree χ₁ χ₂ w₁ w₂
      let m := ambiguityOrder B s₁.degree χ₁ w₁
      Ξ.Nonempty ∧ ∀ ξ ∈ Ξ, (complexTopLaw s₂).map (fun t => t ^ m) =
        (complexTopLaw s₁).map (fun t => ξ ^ m * t ^ m))

/-- Parameter form of the top comparison, after matching the degrees. -/
def TopParametersAgree (Ξ : Set Circle) : PhaseModel → PhaseModel → Prop
  | .fixed t₁ η₁, .fixed t₂ η₂ => t₁ = t₂ ∧ η₂ / η₁ ∈ Ξ
  | .moving d₁ β₁, .moving d₂ β₂ =>
      d₁ = d₂ ∧ β₁ = β₂ ∧ Ξ.Nonempty ∧ (β₁ = 0 ∨ 1 ∈ Ξ)
  | _, _ => False

def topParametersStatement : Prop :=
  ∀ (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (s₁ s₂ : PhaseModel),
    s₁.degree = s₂.degree →
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) →
    (TopPowerAgreement B χ₁ χ₂ w₁ w₂ s₁ s₂ ↔
      TopParametersAgree (comparisonPhases B s₁.degree χ₁ χ₂ w₁ w₂) s₁ s₂)

/-- A measurable generator on paths reads the powered leading phase
from the joint realization and generates the invariant field modulo null sets. -/
def invariantFactorStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (p : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ p) →
    ∀ χ w s ν, sourceData p = some (χ, w, s, ν) →
    ∀ r : Positive, r.val = phaseModelRootOrder p →
    let μ := radialLiftJoint B a ℓ χ w r ν s
    let m := ambiguityOrder B s.degree χ w
    ∃ g : Path ℂ → Circle, Measurable g ∧
      (fun x => x.1 ^ m) =ᵐ[μ] (fun x => g x.2.2) ∧
      GeneratesInvariant (complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ)) shift g

def trivialInvariantStatement : Prop :=
  Ergodic (shift : Path ℂ → Path ℂ) (complexModelLaw .zero : Measure (Path ℂ)) ∧
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ),
    IsAdmissibleComplexModel (.nonzero B a ℓ .haar) →
    Ergodic (shift : Path ℂ → Path ℂ)
      (complexModelLaw (.nonzero B a ℓ .haar) : Measure (Path ℂ))

abbrev TopPowerAgreementType := type_of% TopPowerAgreement
abbrev PhaseAgreementType := type_of% PhaseAgreement
abbrev ModelsAgreeType := type_of% ModelsAgree
abbrev TopParametersAgreeType := type_of% TopParametersAgree

end
end ComplexShiftLimits.QuotientSpec
