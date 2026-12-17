import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws

/-! The prime ranges, laws, and score from the companion's sections 4 and 7.
The definitions use the same objects as the downstream coding interfaces.
Probability and support estimates for the draws use the large-height regime. -/

namespace ComplexShiftLimits.Companion.ScoreDataSpec

open OrdinaryV89

noncomputable section

/-- The constants are fixed as the natural-number height tends to infinity. -/
def AllowedParameters (C₀ D₀ : ℝ) : Prop :=
  1 < D₀ ∧ D₀ + 20 < C₀

abbrev logHeight : CodingDrawsSpec.logHeightType := CodingDrawsSpec.logHeight
abbrev logLogHeight : CodingDrawsSpec.logLogHeightType := CodingDrawsSpec.logLogHeight
abbrev markProbability : CodingDrawsSpec.markProbabilityType := CodingDrawsSpec.markProbability
abbrev walkLength : CodingDrawsSpec.walkLengthType := CodingDrawsSpec.walkLength
abbrev bins : CodingDrawsSpec.binsType := CodingDrawsSpec.bins
abbrev binPrimes : CodingDrawsSpec.binPrimesType := CodingDrawsSpec.binPrimes
abbrev pool : CodingDrawsSpec.poolType := CodingDrawsSpec.pool
abbrev binCount : CodingDrawsSpec.binCountType := CodingDrawsSpec.binCount
abbrev binSize : CodingDrawsSpec.binSizeType := CodingDrawsSpec.binSize
abbrev binLaw : CodingDrawsSpec.binLawType := CodingDrawsSpec.binLaw
abbrev primeLawInBin : CodingDrawsSpec.primeLawInBinType := CodingDrawsSpec.primeLawInBin
abbrev stepLaw : CodingDrawsSpec.stepLawType := CodingDrawsSpec.stepLaw
abbrev stepsLaw : CodingDrawsSpec.stepsLawType := CodingDrawsSpec.stepsLaw
abbrev multiplier : CodingDrawsSpec.multiplierType := CodingDrawsSpec.multiplier
abbrev multiplierLaw : CodingDrawsSpec.multiplierLawType := CodingDrawsSpec.multiplierLaw
abbrev AdmissibleMultiplier : CodingDrawsSpec.AdmissibleMultiplierType := CodingDrawsSpec.AdmissibleMultiplier
abbrev auxiliaryCount : CodingDrawsSpec.auxiliaryCountType := CodingDrawsSpec.auxiliaryCount
abbrev auxiliaryPrimes : CodingDrawsSpec.auxiliaryPrimesType := CodingDrawsSpec.auxiliaryPrimes
abbrev auxiliaryFactors : CodingDrawsSpec.auxiliaryFactorsType := CodingDrawsSpec.auxiliaryFactors
abbrev auxiliaryNormalizer : CodingDrawsSpec.auxiliaryNormalizerType := CodingDrawsSpec.auxiliaryNormalizer
abbrev auxiliaryLaw : CodingDrawsSpec.auxiliaryLawType := CodingDrawsSpec.auxiliaryLaw
abbrev uniformUnit : CodingDrawsSpec.uniformUnitType := CodingDrawsSpec.uniformUnit
abbrev singleMarkLaw : CodingDrawsSpec.singleMarkLawType := CodingDrawsSpec.singleMarkLaw
abbrev Marks : CodingDrawsSpec.MarksType := CodingDrawsSpec.Marks
abbrev marksLaw : CodingDrawsSpec.marksLawType := CodingDrawsSpec.marksLaw
abbrev jointLaw : CodingDrawsSpec.jointLawType := CodingDrawsSpec.jointLaw
abbrev valuationNat : CodingDrawsSpec.valuationNatType := CodingDrawsSpec.valuationNat
abbrev score : CodingDrawsSpec.scoreType := CodingDrawsSpec.score
abbrev totalValuation : CodingDrawsSpec.totalValuationType := CodingDrawsSpec.totalValuation
abbrev totalValuationAtLeastOne : CodingDrawsSpec.totalValuationAtLeastOneType := CodingDrawsSpec.totalValuationAtLeastOne

/-- The common domain on which the local valuations of every integer translate are finite. -/
def FiniteValuationDomain (z : ProfiniteInt) : Prop :=
  ∀ (i : ℤ) (p : Nat.Primes), (z + (i : ProfiniteInt)) p ≠ 0

-- Expected types for the definition bindings in this Spec.
abbrev logHeightType := CodingDrawsSpec.logHeightType
abbrev logLogHeightType := CodingDrawsSpec.logLogHeightType
abbrev markProbabilityType := CodingDrawsSpec.markProbabilityType
abbrev walkLengthType := CodingDrawsSpec.walkLengthType
abbrev binsType := CodingDrawsSpec.binsType
abbrev binPrimesType := CodingDrawsSpec.binPrimesType
abbrev poolType := CodingDrawsSpec.poolType
abbrev binCountType := CodingDrawsSpec.binCountType
abbrev binSizeType := CodingDrawsSpec.binSizeType
abbrev binLawType := CodingDrawsSpec.binLawType
abbrev primeLawInBinType := CodingDrawsSpec.primeLawInBinType
abbrev stepLawType := CodingDrawsSpec.stepLawType
abbrev stepsLawType := CodingDrawsSpec.stepsLawType
abbrev multiplierType := CodingDrawsSpec.multiplierType
abbrev multiplierLawType := CodingDrawsSpec.multiplierLawType
abbrev AdmissibleMultiplierType := CodingDrawsSpec.AdmissibleMultiplierType
abbrev auxiliaryCountType := CodingDrawsSpec.auxiliaryCountType
abbrev auxiliaryPrimesType := CodingDrawsSpec.auxiliaryPrimesType
abbrev auxiliaryFactorsType := CodingDrawsSpec.auxiliaryFactorsType
abbrev auxiliaryNormalizerType := CodingDrawsSpec.auxiliaryNormalizerType
abbrev auxiliaryLawType := CodingDrawsSpec.auxiliaryLawType
abbrev uniformUnitType := CodingDrawsSpec.uniformUnitType
abbrev singleMarkLawType := CodingDrawsSpec.singleMarkLawType
abbrev MarksType := CodingDrawsSpec.MarksType
abbrev marksLawType := CodingDrawsSpec.marksLawType
abbrev jointLawType := CodingDrawsSpec.jointLawType
abbrev valuationNatType := CodingDrawsSpec.valuationNatType
abbrev scoreType := CodingDrawsSpec.scoreType
abbrev totalValuationType := CodingDrawsSpec.totalValuationType
abbrev totalValuationAtLeastOneType := CodingDrawsSpec.totalValuationAtLeastOneType
abbrev AllowedParametersType := ℝ → ℝ → Prop
abbrev FiniteValuationDomainType := ProfiniteInt → Prop

/-- With no draws the multiplier equals one with probability one. -/
def multiplierLawZeroStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ), multiplierLaw H C₀ 0 = MeasureTheory.Measure.dirac 1

end

end ComplexShiftLimits.Companion.ScoreDataSpec
