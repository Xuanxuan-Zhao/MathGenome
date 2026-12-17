import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorPosteriorData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreDraws

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.BScoresSpecs

noncomputable section

open ComplexShiftLimits.Companion
open OrdinaryV89

universe u

-- The single shared family of prime ranges, multiplier laws, marks and scores.
abbrev allowedParametersType := ScoreDataSpec.AllowedParametersType
abbrev allowedParametersValue : allowedParametersType := @ScoreDataSpec.AllowedParameters

abbrev logHeightType := ScoreDataSpec.logHeightType
abbrev logHeightValue : logHeightType := @ScoreDataSpec.logHeight

abbrev logLogHeightType := ScoreDataSpec.logLogHeightType
abbrev logLogHeightValue : logLogHeightType := @ScoreDataSpec.logLogHeight

abbrev markProbabilityType := ScoreDataSpec.markProbabilityType
abbrev markProbabilityValue : markProbabilityType := @ScoreDataSpec.markProbability

abbrev walkLengthType := ScoreDataSpec.walkLengthType
abbrev walkLengthValue : walkLengthType := @ScoreDataSpec.walkLength

abbrev binsType := ScoreDataSpec.binsType
abbrev binsValue : binsType := @ScoreDataSpec.bins

abbrev binPrimesType := ScoreDataSpec.binPrimesType
abbrev binPrimesValue : binPrimesType := @ScoreDataSpec.binPrimes

abbrev poolType := ScoreDataSpec.poolType
abbrev poolValue : poolType := @ScoreDataSpec.pool

abbrev binCountType := ScoreDataSpec.binCountType
abbrev binCountValue : binCountType := @ScoreDataSpec.binCount

abbrev binSizeType := ScoreDataSpec.binSizeType
abbrev binSizeValue : binSizeType := @ScoreDataSpec.binSize

abbrev binLawType := ScoreDataSpec.binLawType
abbrev binLawValue : binLawType := @ScoreDataSpec.binLaw

abbrev primeLawInBinType := ScoreDataSpec.primeLawInBinType
abbrev primeLawInBinValue : primeLawInBinType := @ScoreDataSpec.primeLawInBin

abbrev stepLawType := ScoreDataSpec.stepLawType
abbrev stepLawValue : stepLawType := @ScoreDataSpec.stepLaw

abbrev stepsLawType := ScoreDataSpec.stepsLawType
abbrev stepsLawValue : stepsLawType := @ScoreDataSpec.stepsLaw

abbrev multiplierType := ScoreDataSpec.multiplierType
abbrev multiplierValue : multiplierType := @ScoreDataSpec.multiplier

abbrev multiplierLawType := ScoreDataSpec.multiplierLawType
abbrev multiplierLawValue : multiplierLawType := @ScoreDataSpec.multiplierLaw

abbrev admissibleMultiplierType := ScoreDataSpec.AdmissibleMultiplierType
abbrev admissibleMultiplierValue : admissibleMultiplierType := @ScoreDataSpec.AdmissibleMultiplier

abbrev auxiliaryCountType := ScoreDataSpec.auxiliaryCountType
abbrev auxiliaryCountValue : auxiliaryCountType := @ScoreDataSpec.auxiliaryCount

abbrev auxiliaryPrimesType := ScoreDataSpec.auxiliaryPrimesType
abbrev auxiliaryPrimesValue : auxiliaryPrimesType := @ScoreDataSpec.auxiliaryPrimes

abbrev auxiliaryFactorsType := ScoreDataSpec.auxiliaryFactorsType
abbrev auxiliaryFactorsValue : auxiliaryFactorsType := @ScoreDataSpec.auxiliaryFactors

abbrev auxiliaryNormalizerType := ScoreDataSpec.auxiliaryNormalizerType
abbrev auxiliaryNormalizerValue : auxiliaryNormalizerType := @ScoreDataSpec.auxiliaryNormalizer

abbrev auxiliaryLawType := ScoreDataSpec.auxiliaryLawType
abbrev auxiliaryLawValue : auxiliaryLawType := @ScoreDataSpec.auxiliaryLaw

abbrev uniformUnitType := ScoreDataSpec.uniformUnitType
abbrev uniformUnitValue : uniformUnitType := @ScoreDataSpec.uniformUnit

abbrev singleMarkLawType := ScoreDataSpec.singleMarkLawType
abbrev singleMarkLawValue : singleMarkLawType := @ScoreDataSpec.singleMarkLaw

abbrev marksType := ScoreDataSpec.MarksType
abbrev marksValue : marksType := @ScoreDataSpec.Marks

abbrev marksLawType := ScoreDataSpec.marksLawType
abbrev marksLawValue : marksLawType := @ScoreDataSpec.marksLaw

abbrev jointLawType := ScoreDataSpec.jointLawType
abbrev jointLawValue : jointLawType := @ScoreDataSpec.jointLaw

abbrev valuationNatType := ScoreDataSpec.valuationNatType
abbrev valuationNatValue : valuationNatType := @ScoreDataSpec.valuationNat

abbrev scoreType := ScoreDataSpec.scoreType
abbrev scoreValue : scoreType := @ScoreDataSpec.score

abbrev totalValuationType := ScoreDataSpec.totalValuationType
abbrev totalValuationValue : totalValuationType := @ScoreDataSpec.totalValuation

abbrev totalValuationAtLeastOneType := ScoreDataSpec.totalValuationAtLeastOneType
abbrev totalValuationAtLeastOneValue : totalValuationAtLeastOneType := @ScoreDataSpec.totalValuationAtLeastOne

abbrev finiteValuationDomainType := ScoreDataSpec.FiniteValuationDomainType
abbrev finiteValuationDomainValue : finiteValuationDomainType := @ScoreDataSpec.FiniteValuationDomain

-- The upper sample, candidate divisor masses and mark weights use the same draws.
abbrev unitCutoffType := DivisorPosteriorDataSpec.unitCutoffType
abbrev unitCutoffValue : unitCutoffType := @DivisorPosteriorDataSpec.unitCutoff

abbrev positiveScaleType := DivisorPosteriorDataSpec.positiveScaleType
abbrev positiveScaleValue : positiveScaleType := @DivisorPosteriorDataSpec.positiveScale

abbrev sampleType := DivisorPosteriorDataSpec.sampleType
abbrev sampleValue : sampleType := @DivisorPosteriorDataSpec.sample

abbrev jointType := DivisorPosteriorDataSpec.jointType
abbrev jointValue : jointType := @DivisorPosteriorDataSpec.joint

abbrev sampleLawType := DivisorPosteriorDataSpec.sampleLawType
abbrev sampleLawValue : sampleLawType := @DivisorPosteriorDataSpec.sampleLaw

abbrev scaledLawType := DivisorPosteriorDataSpec.scaledLawType
abbrev scaledLawValue : scaledLawType := @DivisorPosteriorDataSpec.scaledLaw

abbrev densityEventType := DivisorPosteriorDataSpec.densityEventType
abbrev densityEventValue : densityEventType := @DivisorPosteriorDataSpec.densityEvent

abbrev weightType := DivisorPosteriorDataSpec.weightType
abbrev weightValue : weightType := @DivisorPosteriorDataSpec.weight

abbrev totalWeightType := DivisorPosteriorDataSpec.totalWeightType
abbrev totalWeightValue : totalWeightType := @DivisorPosteriorDataSpec.totalWeight

abbrev posteriorType := DivisorPosteriorDataSpec.posteriorType
abbrev posteriorValue : posteriorType := @DivisorPosteriorDataSpec.posterior

abbrev windowOffsetLawType := DivisorPosteriorDataSpec.windowOffsetLawType
abbrev windowOffsetLawValue : windowOffsetLawType := @DivisorPosteriorDataSpec.windowOffsetLaw

abbrev drawLawType := DivisorPosteriorDataSpec.drawLawType
abbrev drawLawValue : drawLawType := @DivisorPosteriorDataSpec.drawLaw

abbrev markedJointType := DivisorPosteriorDataSpec.markedJointType
abbrev markedJointValue : markedJointType := @DivisorPosteriorDataSpec.markedJoint

abbrev poolPrimeType := DivisorPosteriorDataSpec.PoolPrimeType
abbrev poolPrimeValue : poolPrimeType := @DivisorPosteriorDataSpec.PoolPrime

abbrev eligiblePrimesType := DivisorPosteriorDataSpec.eligiblePrimesType
abbrev eligiblePrimesValue : eligiblePrimesType := @DivisorPosteriorDataSpec.eligiblePrimes

abbrev hitPrimesType := DivisorPosteriorDataSpec.hitPrimesType
abbrev hitPrimesValue : hitPrimesType := @DivisorPosteriorDataSpec.hitPrimes

abbrev originPrimesType := DivisorPosteriorDataSpec.originPrimesType
abbrev originPrimesValue : originPrimesType := @DivisorPosteriorDataSpec.originPrimes

abbrev markAverageType := DivisorPosteriorDataSpec.markAverageType
abbrev markAverageValue : markAverageType := @DivisorPosteriorDataSpec.markAverage

abbrev hitWeightType := DivisorPosteriorDataSpec.hitWeightType
abbrev hitWeightValue : hitWeightType := @DivisorPosteriorDataSpec.hitWeight

abbrev originWeightType := DivisorPosteriorDataSpec.originWeightType
abbrev originWeightValue : originWeightType := @DivisorPosteriorDataSpec.originWeight

abbrev offOriginWeightType := DivisorPosteriorDataSpec.offOriginWeightType
abbrev offOriginWeightValue : offOriginWeightType := @DivisorPosteriorDataSpec.offOriginWeight

abbrev rowWeightType := DivisorPosteriorDataSpec.rowWeightType
abbrev rowWeightValue : rowWeightType := @DivisorPosteriorDataSpec.rowWeight

abbrev memBinsStatement := CodingDrawsSpec.memBinsStatement
abbrev memBinPrimesStatement := CodingDrawsSpec.memBinPrimesStatement
abbrev memAuxiliaryPrimesStatement := CodingDrawsSpec.memAuxiliaryPrimesStatement
abbrev auxiliaryFactorStatement := ScoreDrawsSpec.auxiliaryFactorStatement
abbrev auxiliaryLawSingletonStatement := CodingDrawsSpec.auxiliaryLawSingletonStatement
abbrev multiplierLawZeroStatement := ScoreDataSpec.multiplierLawZeroStatement
abbrev singleMarkLawZeroStatement := CodingDrawsSpec.singleMarkLawZeroStatement
abbrev singleMarkLawPositiveStatement := CodingDrawsSpec.singleMarkLawPositiveStatement
abbrev markedJointProductStatement := DivisorPosteriorDataSpec.markedJointProductStatement.{u}
abbrev hitPrimesZeroStatement := DivisorPosteriorDataSpec.hitPrimesZeroStatement
abbrev hitWeightZeroStatement := DivisorPosteriorDataSpec.hitWeightZeroStatement
abbrev rowWeightSplitStatement := DivisorPosteriorDataSpec.rowWeightSplitStatement

/-- On positive integers the ambient dilation index has its ordinary value. -/
def positiveScaleValStatement : Prop :=
  ∀ n : ℕ, 0 < n → (positiveScaleValue n).val = n

/-- The cutoff and residue in a candidate mass are those of the full upper sample. -/
def weightFormulaStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixDataValue Ω)
      (H b : ℕ) (y : Ω) (d : ℕ) [NeZero d],
    weightValue P H b y d =
      by
        classical
        exact if d ∈ auxiliaryFactorsValue H ∧ ResidueSpecs.dividesValue d (P.z y) ∧
            P.u y ≤ (b : ℝ) * d then (d : ℝ≥0∞)⁻¹ else 0

/-- Membership in the hit set means divisibility at the actual signed offset. -/
def memHitPrimesStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b d : ℕ) (z : ResidueSpecs.profiniteIntValue) (h : ℤ)
      (p : poolPrimeValue H C),
    letI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
    p ∈ hitPrimesValue H C b d z h ↔
      (¬ p.val.val ∣ b) ∧
        ResidueSpecs.dividesValue p.val.val
          (ResidueSpecs.translateValue (h * (b : ℤ) * (d : ℤ)) z)

/-- The finite score uses the same local valuation as the residue model. -/
def valuationNatEqStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ResidueSpecs.profiniteIntValue),
    valuationNatValue p z = ResidueSpecs.valuationValue p z

/-- One conull set works for every integer shift and every prime. -/
def finiteValuationsHaarStatement : Prop :=
  ∀ᵐ z ∂ResidueSpecs.haarValue, finiteValuationDomainValue z

def finiteValuationsPrefixStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixDataValue Ω)
      (t : BPrefixModelSpecs.cutoffValue),
    ∀ᵐ x ∂P.M t, finiteValuationDomainValue (P.z x)

def finiteValuationsDilationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixModelValue Ω)
      (t : BPrefixModelSpecs.cutoffValue) (a : ℕ+),
    ∀ᵐ x ∂P.M t, finiteValuationDomainValue (P.z (P.D a x))

end

end ArithmeticShiftLaws.BScoresSpecs
