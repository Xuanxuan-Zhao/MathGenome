import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPosterior
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHits

open MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.Companion.DivisorPosteriorDataSpec

open OrdinaryV89
open CodingModelSpec (Cutoff PrefixData)
open CodingDrawsSpec (Marks auxiliaryLaw marksLaw)

noncomputable section

universe u

abbrev unitCutoffType := Cutoff
abbrev unitCutoff : unitCutoffType := CodingPosteriorSpec.unitCutoff

abbrev positiveScaleType := ℕ → ℕ+
abbrev positiveScale : positiveScaleType := CodingPosteriorSpec.positiveScale

abbrev sampleType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → Ω × ℕ → Ω × ℕ

/-- Send the initial sample to its dilation and keep the auxiliary integer. -/
abbrev sample : sampleType.{u} := @CodingPosteriorSpec.sample

abbrev jointType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → ℕ → Measure (Ω × ℕ)

/-- Law of the dilated sample and the auxiliary integer at fixed multiplier. -/
abbrev joint : jointType.{u} := @CodingPosteriorSpec.joint

abbrev sampleLawType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → ℕ → Measure Ω
abbrev sampleLaw : sampleLawType.{u} := @CodingPosteriorSpec.sampleLaw

abbrev scaledLawType := sampleLawType.{u}
abbrev scaledLaw : scaledLawType.{u} := @CodingPosteriorSpec.scaledLaw

abbrev densityEventType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → ℕ → Set Ω
abbrev densityEvent : densityEventType.{u} := @CodingPosteriorSpec.densityEvent

abbrev weightType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → ℕ → Ω → ℕ → ℝ≥0∞

/-- Unnormalized reciprocal-divisor weight, including the real cutoff. -/
abbrev weight : weightType.{u} := @CodingPosteriorSpec.weight

abbrev totalWeightType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ → ℕ → Ω → ℝ≥0∞
abbrev totalWeight : totalWeightType.{u} := @CodingPosteriorSpec.totalWeight

abbrev posteriorType := weightType.{u}

/-- Normalized mass at an auxiliary integer for the entire upper sample. -/
abbrev posterior : posteriorType.{u} := @CodingPosteriorSpec.posterior

abbrev windowOffsetLawType := Measure ℝ

/-- Uniform law of the independent window offset on the half-open unit interval. -/
abbrev windowOffsetLaw : windowOffsetLawType := volume.restrict (Set.Ico 0 1)

abbrev drawLawType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω →
  ∀ (H : ℕ) (C₀ _D₀ : ℝ), Measure ((Ω × ℕ) × (Marks H C₀ × ℝ))

/-- The product law of the initial sample, auxiliary integer, marks, and window offset. -/
abbrev drawLaw : drawLawType.{u} := fun P H C₀ D₀ =>
    ((P.M unitCutoff).prod (auxiliaryLaw H)).prod ((marksLaw H C₀ D₀).prod windowOffsetLaw)

abbrev markedJointType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω →
  ∀ (H : ℕ) (C₀ _D₀ : ℝ), ℕ → Measure ((Ω × ℕ) × (Marks H C₀ × ℝ))

/-- Send the initial sample to its dilation and retain the other draws. -/
abbrev markedJoint : markedJointType.{u} := fun P H C₀ D₀ b => (drawLaw P H C₀ D₀).map (Prod.map (sample P b) id)

abbrev PoolPrimeType := ℕ → ℝ → Type
abbrev PoolPrime : PoolPrimeType := CodingHitsSpec.PoolPrime

abbrev eligiblePrimesType := CodingHitsSpec.eligiblePrimesType
abbrev eligiblePrimes : eligiblePrimesType := CodingHitsSpec.eligiblePrimes

abbrev hitPrimesType := CodingHitsSpec.hitPrimesType
abbrev hitPrimes : hitPrimesType := CodingHitsSpec.hitPrimes

abbrev originPrimesType := CodingHitsSpec.originPrimesType
abbrev originPrimes : originPrimesType := CodingHitsSpec.originPrimes

abbrev markAverageType := CodingHitsSpec.markAverageType
abbrev markAverage : markAverageType := @CodingHitsSpec.markAverage

abbrev hitWeightType := CodingHitsSpec.hitWeightType
abbrev hitWeight : hitWeightType := CodingHitsSpec.hitWeight

abbrev originWeightType := CodingHitsSpec.originWeightType
abbrev originWeight : originWeightType := CodingHitsSpec.originWeight

abbrev offOriginWeightType := CodingHitsSpec.offOriginWeightType
abbrev offOriginWeight : offOriginWeightType := CodingHitsSpec.offOriginWeight

abbrev rowWeightType := CodingHitsSpec.rowWeightType
abbrev rowWeight : rowWeightType := CodingHitsSpec.rowWeight

def markedJointProductStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (H : ℕ) (C₀ D₀ : ℝ) (b : ℕ),
    markedJoint P H C₀ D₀ b = (joint P H b).prod ((marksLaw H C₀ D₀).prod windowOffsetLaw)

def memHitPrimesStatement : Prop := CodingHitsSpec.memHitPrimesStatement
def hitPrimesZeroStatement : Prop := CodingHitsSpec.hitPrimesZeroStatement
def hitWeightZeroStatement : Prop := CodingHitsSpec.hitWeightZeroStatement
def rowWeightSplitStatement : Prop := CodingHitsSpec.rowWeightSplitStatement

end

end ComplexShiftLimits.Companion.DivisorPosteriorDataSpec
