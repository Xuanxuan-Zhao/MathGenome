import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCodeData

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators

namespace ArithmeticShiftLaws.BCodingDataSpecs

noncomputable section

universe u

abbrev divisorLawType := CodingWeightSpec.divisorLawType
def divisorLawValue : divisorLawType := CodingWeightSpec.DivisorLaw

abbrev valuationCutoffType := CodingWeightSpec.cutoffType
def valuationCutoffValue : valuationCutoffType := CodingWeightSpec.Cutoff

abbrev weightValuationType := CodingWeightSpec.valuationType
def weightValuationValue : weightValuationType := ResidueSpecs.extendedValuationValue

abbrev usesPrimesType := CodingWeightSpec.usesPrimesType
def usesPrimesValue : usesPrimesType := CodingWeightSpec.DivisorLaw.usesPrimes

abbrev primesAboveType := CodingWeightSpec.primesAboveType
def primesAboveValue : primesAboveType := CodingWeightSpec.primesAbove

abbrev quotientType := CodingWeightSpec.quotientType
def quotientValue : quotientType := CodingWeightSpec.quotient

abbrev weightType := CodingWeightSpec.weightType
def weightValue : weightType := by
  classical
  exact fun {_} π w z => ∑ a ∈ π.mass.support,
    letI : NeZero (a : ℕ) := ⟨a.ne_zero⟩
    if ResidueSpecs.dividesValue (a : ℕ) z then
      ((a : ℕ) : ℝ) * π.mass a * w.toFun (quotientValue a z)
    else 0

abbrev completedPrefixType := CodingSeedSpec.completedPrefixType
def completedPrefixValue : completedPrefixType := @CodingSeedSpec.completedPrefix

abbrev decoderInformationType := CodingSeedSpec.decoderInformationType
def decoderInformationValue : decoderInformationType := @CodingSeedSpec.decoderInformation

abbrev seedMessageEntropyType := CodingSeedSpec.messageEntropyType
def seedMessageEntropyValue : seedMessageEntropyType := @CodingSeedSpec.messageEntropy

abbrev seedErrorType := CodingSeedSpec.weightedErrorType
def seedErrorValue : seedErrorType := @CodingSeedSpec.weightedError

abbrev seedType := CodingSeedSpec.seedType
def seedValue : seedType := @CodingSeedSpec.Seed

abbrev seedWeightType := CodingSeedSpec.rhoType
def seedWeightValue : seedWeightType := @CodingSeedSpec.Seed.rho

abbrev seedEntropyType := CodingSeedSpec.entropyType
def seedEntropyValue : seedEntropyType := @CodingSeedSpec.Seed.K₀

abbrev hasSeedsType := CodingSeedSpec.hasSeedsType
def hasSeedsValue : hasSeedsType := @CodingSeedSpec.HasSeeds

abbrev blockType := CodingCodeSpec.blockType
def blockValue : blockType := @CodingCodeSpec.Block

abbrev blockWeightType := CodingCodeSpec.blockWeightType
def blockWeightValue : blockWeightType := @CodingCodeSpec.blockWeight

abbrev cutoffMassType := CodingCodeSpec.blockRealType
def cutoffMassValue : cutoffMassType := @CodingCodeSpec.cutoffMass

abbrev blockMessageEntropyType := CodingCodeSpec.blockRealType
def blockMessageEntropyValue : blockMessageEntropyType := @CodingCodeSpec.messageEntropy

abbrev blockErrorType := CodingCodeSpec.errorType
def blockErrorValue : blockErrorType := @CodingCodeSpec.error

abbrev absoluteErrorType := CodingCodeSpec.absoluteErrorType
def absoluteErrorValue : absoluteErrorType := @CodingCodeSpec.absoluteError

abbrev entropySavingType := CodingCodeSpec.entropySavingType
def entropySavingValue : entropySavingType := @CodingCodeSpec.entropySaving

abbrev asymptoticDataType := CodingCodeSpec.asymptoticDataType
def asymptoticDataValue : asymptoticDataType := @CodingCodeSpec.asymptoticData

abbrev squaredCodeType := CodingCodeSpec.codeType
def squaredCodeValue : squaredCodeType := @CodingCodeSpec.squaredCode

abbrev absoluteCodeType := CodingCodeSpec.codeType
def absoluteCodeValue : absoluteCodeType := @CodingCodeSpec.absoluteCode

/-- The paper's divisibility gate is precisely the image of multiplication. -/
def dividesIffStatement : Prop :=
  ∀ (a : ℕ+) (z : ResidueSpecs.profiniteIntValue),
    letI : NeZero (a : ℕ) := ⟨a.ne_zero⟩
    ResidueSpecs.dividesValue (a : ℕ) z ↔
      ∃ x : ResidueSpecs.profiniteIntValue, ((a : ℕ) : ResidueSpecs.profiniteIntValue) * x = z

def quotientMulStatement : Prop := CodingWeightSpec.quotientMulStatement

def mulQuotientStatement : Prop :=
  ∀ (a : ℕ+) (z : ResidueSpecs.profiniteIntValue),
    letI : NeZero (a : ℕ) := ⟨a.ne_zero⟩
    ResidueSpecs.dividesValue (a : ℕ) z →
      ((a : ℕ) : ResidueSpecs.profiniteIntValue) * quotientValue a z = z

def measurableQuotientStatement : Prop := CodingWeightSpec.measurableQuotientStatement
def measurableWeightStatement : Prop := CodingWeightSpec.measurableWeightStatement

def completedPrefixApplyStatement : Prop := CodingSeedSpec.completedPrefixApplyStatement.{u}
def completedPrefixProbabilityStatement : Prop :=
  CodingSeedSpec.completedPrefixProbabilityStatement.{u}
def decoderInformationLeCompletedStatement : Prop :=
  CodingSeedSpec.decoderInformationLeCompletedStatement.{u}
def extendPrefixDecoderStatement : Prop :=
  ComplexShiftLimits.Companion.InitialCodeDataSpec.extendPrefixDecoder.{u}
def blockBorelVersionsStatement : Prop :=
  ComplexShiftLimits.Companion.WeightedCodeDataSpec.blockBorelVersionsStatement.{u}

/-- The expectation of the normalized block loss equals the normalized sum of
the expected coordinate losses, for both powers used in the manuscript. -/
def blockErrorAsMeanStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : CodingModelSpec.PrefixModel Ω}
    {N : ℕ+} (D : blockValue P N) (O : CodingObservableSpec.Observable P) (r : ℕ),
    blockErrorValue D O r =
      (∑ i : Fin (N : ℕ), P.toPrefixData.expectation D.T (fun x =>
        blockWeightValue D (P.z x + (i.val : ResidueSpecs.profiniteIntValue)) *
          |CodingObservableSpec.word O (N : ℕ) x i - D.B x i| ^ r)) / ((N : ℕ) : ℝ)

end

end ArithmeticShiftLaws.BCodingDataSpecs
