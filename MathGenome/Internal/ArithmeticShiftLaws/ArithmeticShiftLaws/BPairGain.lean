import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPairGain
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PairGain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData

namespace ArithmeticShiftLaws.BPairGain

noncomputable section

open BPairGainSpecs ComplexShiftLimits.Companion OrdinaryV89

abbrev PrimePair : primePairType := primePairValue
abbrev binExponent : binExponentType := @binExponentValue
abbrev binIndex : binIndexType := @binIndexValue
abbrev pairProduct : pairProductType := @pairProductValue
abbrev pairBinIndex : pairBinIndexType := @pairBinIndexValue
abbrev pairBinSize : pairBinSizeType := @pairBinSizeValue
abbrev pairCoefficient : pairCoefficientType := @pairCoefficientValue
abbrev AdmissiblePairExchange : admissiblePairExchangeType := @admissiblePairExchangeValue
abbrev admissiblePairExchanges : admissiblePairExchangesType := @admissiblePairExchangesValue
abbrev PairDivides : pairDividesType := @pairDividesValue
abbrev boundedGainWeight : boundedGainWeightType := boundedGainWeightValue

theorem binExponentCorrect : binExponentCorrectStatement := CodingPairData.binExponent_correct

theorem symmetry : symmetryStatement := PairGain.symmetry

theorem columnBound : columnBoundStatement := PairGain.columnBound

theorem productComparison : productComparisonStatement := PairGain.productComparison

theorem sizeComparison : sizeComparisonStatement := PairGain.sizeComparison

theorem gainFormula : gainFormulaStatement := by
  intro H C b z
  rfl

theorem gainPointwise : gainPointwiseStatement := PairGain.gainPointwise

theorem gainDependsOnValuations : gainDependsOnValuationsStatement := by
  intro H C b z y h
  exact CodingPairGain.boundedGainWeight_eq_of_valuation H C b h

theorem gainLower : gainLowerStatement := PairGain.gainLower

end

end ArithmeticShiftLaws.BPairGain
