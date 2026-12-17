import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedCodeData

open MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.BCodingData

noncomputable section

open BCodingDataSpecs

/-- A finite probability law on positive divisors. -/
abbrev DivisorLaw : divisorLawType := CodingWeightSpec.DivisorLaw
/-- A measurable cutoff in `[0, 1]` determined by valuations at a finite prime set. -/
abbrev ValuationCutoff : valuationCutoffType := CodingWeightSpec.Cutoff
abbrev weightValuation : weightValuationType := CodingWeightSpec.valuation
abbrev usesPrimes : usesPrimesType := CodingWeightSpec.DivisorLaw.usesPrimes
abbrev primesAbove : primesAboveType := CodingWeightSpec.primesAbove
/-- Division on the image of multiplication, extended to a total function. -/
abbrev quotient : quotientType := CodingWeightSpec.quotient
/-- The shared weight for seeds and blocks, with zero contribution outside each divisor gate. -/
abbrev weight : weightType := @CodingWeightSpec.weight

abbrev completedPrefix : completedPrefixType := @CodingSeedSpec.completedPrefix
abbrev decoderInformation : decoderInformationType := @CodingSeedSpec.decoderInformation
abbrev seedMessageEntropy : seedMessageEntropyType := @CodingSeedSpec.messageEntropy
abbrev seedError : seedErrorType := @CodingSeedSpec.weightedError
/-- Initial coding data at a positive accuracy. -/
abbrev Seed : seedType := @CodingSeedSpec.Seed
abbrev Seed.rho : seedWeightType := @CodingSeedSpec.Seed.rho
abbrev Seed.K₀ : seedEntropyType := @CodingSeedSpec.Seed.K₀
/-- Initial codes with decreasing accuracy parameter and escaping weight primes. -/
abbrev HasSeeds : hasSeedsType := @CodingSeedSpec.HasSeeds

/-- Target data at a single positive block length with one decoded word for all divisors. -/
abbrev Block : blockType := @CodingCodeSpec.Block
abbrev blockWeight : blockWeightType := @CodingCodeSpec.blockWeight
abbrev cutoffMass : cutoffMassType := @CodingCodeSpec.cutoffMass
abbrev blockMessageEntropy : blockMessageEntropyType := @CodingCodeSpec.messageEntropy
abbrev blockError : blockErrorType := @CodingCodeSpec.error
abbrev absoluteError : absoluteErrorType := @CodingCodeSpec.absoluteError
abbrev entropySaving : entropySavingType := @CodingCodeSpec.entropySaving
abbrev asymptoticData : asymptoticDataType := @CodingCodeSpec.asymptoticData
/-- The target sequence with vanishing weighted squared loss. -/
abbrev squaredCode : squaredCodeType := @CodingCodeSpec.squaredCode
/-- The sequence with vanishing weighted absolute loss used for common prediction. -/
abbrev absoluteCode : absoluteCodeType := @CodingCodeSpec.absoluteCode

theorem dividesIff : dividesIffStatement := CodingWeight.divides_iff

theorem quotientMul : quotientMulStatement := CodingWeight.quotient_mul

theorem mulQuotient : mulQuotientStatement := CodingWeight.mul_quotient

theorem measurableQuotient : measurableQuotientStatement := CodingWeight.measurable_quotient

theorem measurableWeight : measurableWeightStatement := CodingWeight.measurable_weight

theorem completedPrefixApply : completedPrefixApplyStatement := CodingSeed.completedPrefix_apply

theorem completedPrefixProbability : completedPrefixProbabilityStatement :=
  CodingSeed.completedPrefix_probability

theorem decoderInformationLeCompleted : decoderInformationLeCompletedStatement :=
  CodingSeed.decoderInformation_le_completed

theorem extendPrefixDecoder : extendPrefixDecoderStatement :=
  ComplexShiftLimits.Companion.InitialCodeData.extendPrefixDecoder

theorem blockBorelVersions : blockBorelVersionsStatement :=
  ComplexShiftLimits.Companion.WeightedCodeData.blockBorelVersions

theorem blockErrorAsMean : blockErrorAsMeanStatement := by
  intro Ω _ P N D O r
  unfold blockErrorValue CodingCodeSpec.error CodingModelSpec.PrefixData.expectation
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    CodingCode.integrable_weighted_letter_error D O r i)]
  rfl

end

end ArithmeticShiftLaws.BCodingData
