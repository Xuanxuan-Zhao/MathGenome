import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData

namespace ArithmeticShiftLaws.DTwoScaleDataSpec

noncomputable section

/-- Scale separation, prime families and the common sample law. -/
abbrev AdmissibleB := @ComplexShiftLimits.Companion.TwoScaleDataSpec.AdmissibleB
abbrev largePrimes := @ComplexShiftLimits.Companion.TwoScaleDataSpec.largePrimes
abbrev smallPrimes := @ComplexShiftLimits.Companion.TwoScaleDataSpec.smallPrimes
abbrev cutoff := @ComplexShiftLimits.Companion.TwoScaleDataSpec.cutoff
abbrev Sample := @ComplexShiftLimits.Companion.TwoScaleDataSpec.Sample
abbrev law := @ComplexShiftLimits.Companion.TwoScaleDataSpec.law

/-- A readable background, its conditional phase law and the shared decoder. -/
abbrev PredictionContext := @ComplexShiftLimits.Companion.TwoScaleDataSpec.PredictionContext
abbrev VectorPrediction := @ComplexShiftLimits.Companion.TwoScaleDataSpec.VectorPrediction
abbrev conditionalMessageSupport := @ComplexShiftLimits.Companion.TwoScaleDataSpec.conditionalMessageSupport
abbrev word := @ComplexShiftLimits.Companion.TwoScaleDataSpec.word

/-- Normalized progression, interval and prime-family means. -/
abbrev rowMean := @ComplexShiftLimits.Companion.TwoScaleDataSpec.rowMean
abbrev intervalMean := @ComplexShiftLimits.Companion.TwoScaleDataSpec.intervalMean
abbrev primeMean := @ComplexShiftLimits.Companion.TwoScaleDataSpec.primeMean

/-- Signed readings of the word and its division into blocks of length `P`. -/
abbrev zeroExtendWord := @ComplexShiftLimits.Companion.TwoScaleDataSpec.zeroExtendWord
abbrev blockIndex := @ComplexShiftLimits.Companion.TwoScaleDataSpec.blockIndex
abbrev firstBlock := @ComplexShiftLimits.Companion.TwoScaleDataSpec.firstBlock

/-- Errors against the shifted projected readings and the asymptotic success conditions. -/
abbrev discrepancy := @ComplexShiftLimits.Companion.TwoScaleDataSpec.discrepancy
abbrev combinedError := @ComplexShiftLimits.Companion.TwoScaleDataSpec.combinedError
abbrev messageRate := @ComplexShiftLimits.Companion.TwoScaleDataSpec.messageRate
abbrev Successful := @ComplexShiftLimits.Companion.TwoScaleDataSpec.Successful

abbrev AdmissibleBType := type_of% @AdmissibleB
abbrev largePrimesType := type_of% @largePrimes
abbrev smallPrimesType := type_of% @smallPrimes
abbrev cutoffType := type_of% @cutoff
abbrev SampleType := type_of% @Sample
abbrev lawType := type_of% @law
abbrev PredictionContextType := type_of% @PredictionContext
abbrev VectorPredictionType := type_of% @VectorPrediction
abbrev conditionalMessageSupportType := type_of% @conditionalMessageSupport
abbrev wordType := type_of% @word
abbrev rowMeanType := type_of% @rowMean
abbrev intervalMeanType := type_of% @intervalMean
abbrev primeMeanType := type_of% @primeMean
abbrev zeroExtendWordType := type_of% @zeroExtendWord
abbrev blockIndexType := type_of% @blockIndex
abbrev firstBlockType := type_of% @firstBlock
abbrev discrepancyType := type_of% @discrepancy
abbrev combinedErrorType := type_of% @combinedError
abbrev messageRateType := type_of% @messageRate
abbrev SuccessfulType := type_of% @Successful

end

end ArithmeticShiftLaws.DTwoScaleDataSpec
