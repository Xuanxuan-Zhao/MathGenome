import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PairGain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairGain

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.PairGain

open OrdinaryV89

noncomputable section

abbrev poolPrime : PairGainSpec.poolPrimeType := PairGainSpec.poolPrime
abbrev primePair : PairGainSpec.primePairType := PairGainSpec.primePair
abbrev binExponent : PairGainSpec.binExponentType := PairGainSpec.binExponent
abbrev binIndex : PairGainSpec.binIndexType := PairGainSpec.binIndex
abbrev pairProduct : PairGainSpec.pairProductType := PairGainSpec.pairProduct
abbrev pairBinIndex : PairGainSpec.pairBinIndexType := PairGainSpec.pairBinIndex
abbrev pairBinSize : PairGainSpec.pairBinSizeType := PairGainSpec.pairBinSize
abbrev pairCoefficient : PairGainSpec.pairCoefficientType := PairGainSpec.pairCoefficient
abbrev admissiblePairExchange : PairGainSpec.admissiblePairExchangeType :=
  PairGainSpec.admissiblePairExchange
abbrev admissiblePairExchanges : PairGainSpec.admissiblePairExchangesType :=
  PairGainSpec.admissiblePairExchanges
abbrev pairDivides : PairGainSpec.pairDividesType := PairGainSpec.pairDivides
abbrev boundedGainWeight : PairGainSpec.boundedGainWeightType := PairGainSpec.boundedGainWeight

theorem symmetry : PairGainSpec.symmetryStatement :=
  CodingPairGain.symmetry

theorem columnBound : PairGainSpec.columnBoundStatement :=
  CodingPairGain.columnBound

theorem productComparison : PairGainSpec.productComparisonStatement :=
  CodingPairGain.productComparison

theorem sizeComparison : PairGainSpec.sizeComparisonStatement := by
  obtain ⟨K, hK, hcompare⟩ := CodingPairGain.sizeComparison
  exact ⟨K, hK, fun C D h => hcompare C D h.1 h.2⟩

theorem gainPointwise : PairGainSpec.gainPointwiseStatement :=
  CodingPairGain.gainPointwise

theorem gainLower : PairGainSpec.gainLowerStatement := by
  obtain ⟨c, hc, hlower⟩ := CodingPairGain.gainLower
  refine ⟨c, hc, fun C D h => ?_⟩
  filter_upwards [hlower C D h.1 h.2] with H hH b hb
  rw [integral_congr_ae (gainPointwise H C b).2.2]
  exact hH b hb

end

end ComplexShiftLimits.Companion.PairGain
