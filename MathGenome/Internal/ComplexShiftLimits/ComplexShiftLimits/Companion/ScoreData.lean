import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

namespace ComplexShiftLimits.Companion.ScoreData

open OrdinaryV89

noncomputable section

/-! The companion uses the canonical coding draws, so its score and laws can
be passed directly to the existing coding lemmas. -/

abbrev logHeight : ScoreDataSpec.logHeightType := ScoreDataSpec.logHeight
abbrev logLogHeight : ScoreDataSpec.logLogHeightType := ScoreDataSpec.logLogHeight
abbrev markProbability : ScoreDataSpec.markProbabilityType := ScoreDataSpec.markProbability
abbrev walkLength : ScoreDataSpec.walkLengthType := ScoreDataSpec.walkLength
abbrev bins : ScoreDataSpec.binsType := ScoreDataSpec.bins
abbrev binPrimes : ScoreDataSpec.binPrimesType := ScoreDataSpec.binPrimes
abbrev pool : ScoreDataSpec.poolType := ScoreDataSpec.pool
abbrev binCount : ScoreDataSpec.binCountType := ScoreDataSpec.binCount
abbrev binSize : ScoreDataSpec.binSizeType := ScoreDataSpec.binSize
abbrev binLaw : ScoreDataSpec.binLawType := ScoreDataSpec.binLaw
abbrev primeLawInBin : ScoreDataSpec.primeLawInBinType := ScoreDataSpec.primeLawInBin
abbrev stepLaw : ScoreDataSpec.stepLawType := ScoreDataSpec.stepLaw
abbrev stepsLaw : ScoreDataSpec.stepsLawType := ScoreDataSpec.stepsLaw
abbrev multiplier : ScoreDataSpec.multiplierType := ScoreDataSpec.multiplier
abbrev multiplierLaw : ScoreDataSpec.multiplierLawType := ScoreDataSpec.multiplierLaw
abbrev AdmissibleMultiplier : ScoreDataSpec.AdmissibleMultiplierType := ScoreDataSpec.AdmissibleMultiplier
abbrev auxiliaryCount : ScoreDataSpec.auxiliaryCountType := ScoreDataSpec.auxiliaryCount
abbrev auxiliaryPrimes : ScoreDataSpec.auxiliaryPrimesType := ScoreDataSpec.auxiliaryPrimes
abbrev auxiliaryFactors : ScoreDataSpec.auxiliaryFactorsType := ScoreDataSpec.auxiliaryFactors
abbrev auxiliaryNormalizer : ScoreDataSpec.auxiliaryNormalizerType := ScoreDataSpec.auxiliaryNormalizer
abbrev auxiliaryLaw : ScoreDataSpec.auxiliaryLawType := ScoreDataSpec.auxiliaryLaw
abbrev uniformUnit : ScoreDataSpec.uniformUnitType := ScoreDataSpec.uniformUnit
abbrev singleMarkLaw : ScoreDataSpec.singleMarkLawType := ScoreDataSpec.singleMarkLaw
abbrev Marks : ScoreDataSpec.MarksType := ScoreDataSpec.Marks
abbrev marksLaw : ScoreDataSpec.marksLawType := ScoreDataSpec.marksLaw
abbrev jointLaw : ScoreDataSpec.jointLawType := ScoreDataSpec.jointLaw
abbrev valuationNat : ScoreDataSpec.valuationNatType := ScoreDataSpec.valuationNat
abbrev score : ScoreDataSpec.scoreType := ScoreDataSpec.score
abbrev totalValuation : ScoreDataSpec.totalValuationType := ScoreDataSpec.totalValuation
abbrev totalValuationAtLeastOne : ScoreDataSpec.totalValuationAtLeastOneType := ScoreDataSpec.totalValuationAtLeastOne
abbrev AllowedParameters : ScoreDataSpec.AllowedParametersType := ScoreDataSpec.AllowedParameters
abbrev FiniteValuationDomain : ScoreDataSpec.FiniteValuationDomainType := ScoreDataSpec.FiniteValuationDomain

theorem multiplierLawZero : ScoreDataSpec.multiplierLawZeroStatement :=
  CodingDraws.multiplierLawZero

end

end ComplexShiftLimits.Companion.ScoreData
