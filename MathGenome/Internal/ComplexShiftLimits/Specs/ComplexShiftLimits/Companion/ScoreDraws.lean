import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Draws

open Filter MeasureTheory OrdinaryV89
open scoped ENNReal Topology

namespace ComplexShiftLimits.Companion.ScoreDrawsSpec

open ScoreDataSpec

abbrev stepLawSingletonStatement := ShiftLimits.Coding.DrawsSpec.stepLawSingletonStatement
abbrev validDrawsStatement := CodingBinsSpec.validDrawsStatement

/-- The bin and within-bin measures, and the two measures of independent draws,
are probabilities at all sufficiently large heights. -/
def productLawsProbabilityStatement : Prop :=
  ∀ C D : ℝ, AllowedParameters C D → ∀ᶠ H : ℕ in atTop,
    IsProbabilityMeasure (binLaw H C) ∧
    (∀ i ∈ bins H C, IsProbabilityMeasure (primeLawInBin i)) ∧
    (∀ j : ℕ, IsProbabilityMeasure (stepsLaw H C j)) ∧
    IsProbabilityMeasure (marksLaw H C D)

abbrev auxiliaryFactorStatement := ShiftLimits.Coding.DrawsSpec.auxiliaryFactorStatement
abbrev auxiliaryLawSingletonStatement := CodingDrawsSpec.auxiliaryLawSingletonStatement
abbrev multiplierSupportStatement := ShiftLimits.Coding.DrawsSpec.multiplierSupportStatement
abbrev singleMarkLawZeroStatement := CodingDrawsSpec.singleMarkLawZeroStatement
abbrev singleMarkLawPositiveStatement := CodingDrawsSpec.singleMarkLawPositiveStatement
abbrev markSupportStatement := ShiftLimits.Coding.DrawsSpec.markSupportStatement

abbrev separatedPrimesStatement := CodingBinsSpec.separatedPrimesStatement

/-- Both ranges eventually escape every fixed bound. -/
def primeRangesEscapeStatement : Prop :=
  ∀ C D : ℝ, AllowedParameters C D → ∀ B : ℕ,
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ pool H C ∪ auxiliaryPrimes H, B < p.val

abbrev binCountLimitStatement := CodingBinsSpec.binCountLimitStatement
abbrev binSizeBoundsStatement := CodingBinsSpec.binSizeBoundsStatement
abbrev binsOutgrowWalkStatement := CodingBinsSpec.binsOutgrowWalkStatement
/-- The ratio of bin size to walk length diverges uniformly over the whole bins. -/
def binSizeRatioDivergesStatement : Prop :=
  ∀ C D : ℝ, AllowedParameters C D → ∀ A : ℝ,
    ∀ᶠ H : ℕ in atTop, 0 < walkLength H C ∧
      ∀ i ∈ bins H C, A < (binSize i : ℝ) / (walkLength H C : ℝ)

abbrev primeDrawBoundStatement := CodingBinsSpec.primeDrawBoundStatement
abbrev poolMassLimitStatement := CodingBinsSpec.poolMassLimitStatement
abbrev middleMassLimitStatement := CodingBinsSpec.middleMassLimitStatement
abbrev poolProductLimitStatement := CodingBinsSpec.poolProductLimitStatement
abbrev auxiliaryMassLimitStatement := CodingBinsSpec.auxiliaryMassLimitStatement
abbrev multiplierSizesStatement := CodingBinsSpec.multiplierSizesStatement

/-- Every integer translate has finite valuations on a common Haar-conull set. -/
def finiteValuationDomainStatement : Prop :=
  ∀ᵐ z ∂ProfiniteInt.haar, FiniteValuationDomain z

abbrev scoreIncrementStatement := ShiftLimits.Coding.DrawsSpec.scoreIncrementStatement
abbrev scoreChangeStatement := ShiftLimits.Coding.DrawsSpec.scoreChangeStatement
abbrev scoreMomentBoundStatement := ShiftLimits.Coding.DrawsSpec.scoreMomentBoundStatement

end ComplexShiftLimits.Companion.ScoreDrawsSpec
