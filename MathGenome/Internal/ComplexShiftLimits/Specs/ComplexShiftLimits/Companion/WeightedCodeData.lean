import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorWeights
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.WeightedCodeDataSpec

open CodingCodeSpec (Block blockWeight cutoffMass messageEntropy error absoluteError
  entropySaving asymptoticData squaredCode absoluteCode)

noncomputable section

universe u v

def blockType := CodingCodeSpec.blockType.{u}
def blockWeightType := CodingCodeSpec.blockWeightType.{u}
def blockRealType := CodingCodeSpec.blockRealType.{u}
def errorType := CodingCodeSpec.errorType.{u}
def absoluteErrorType := CodingCodeSpec.absoluteErrorType.{u}
def entropySavingType := CodingCodeSpec.entropySavingType.{u}
def asymptoticDataType := CodingCodeSpec.asymptoticDataType.{u}
def codeType := CodingCodeSpec.codeType.{u}

def blockValue : blockType.{u} := @Block
def blockWeightValue : blockWeightType.{u} := @blockWeight
def cutoffMassValue : blockRealType.{u} := @cutoffMass
def messageEntropyValue : blockRealType.{u} := @messageEntropy
def errorValue : errorType.{u} := @error
def absoluteErrorValue : absoluteErrorType.{u} := @absoluteError
def entropySavingValue : entropySavingType.{u} := @entropySaving
def asymptoticDataValue : asymptoticDataType.{u} := @asymptoticData
def squaredCodeValue : codeType.{u} := @squaredCode
def absoluteCodeValue : codeType.{u} := @absoluteCode

/-- A prefix-measurable map has a Borel representative, extended by a fixed
value outside its prefix. -/
def prefixBorelVersionStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : CodingModelSpec.PrefixData Ω)
    (T : CodingModelSpec.Cutoff) {β : Type v} [MeasurableSpace β] [StandardBorelSpace β]
    (b : β) (f : Ω → β), NullMeasurable f (P.M T) →
      ∃ g : Ω → β, Measurable g ∧ f =ᵐ[P.M T] g ∧ ∀ x, T.val < P.u x → g x = b

/-- The message and bounded decoded word have Borel versions on the same sample
space, with the word still readable from the prior information and the message. -/
def blockBorelVersionsStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : CodingModelSpec.PrefixModel Ω} {N : ℕ+}
    (D : Block P N),
    ∃ (C : Ω → Fin D.alphabetSize) (B : Ω → Fin (N : ℕ) → ℝ),
      Measurable C ∧ Measurable B ∧
      D.C =ᵐ[P.M D.T] C ∧ D.B =ᵐ[P.M D.T] B ∧
      (∀ x i, |B x i| ≤ 1) ∧
      EventuallyMeasurable (P.toPrefixData.lowPrimeInformation ((N : ℕ) : ℝ) ⊔
        MeasurableSpace.comap C inferInstance) (ae (P.M D.T)) B

end

end ComplexShiftLimits.Companion.WeightedCodeDataSpec
