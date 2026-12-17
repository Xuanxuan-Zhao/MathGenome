import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorPosteriorData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingHits

open MeasureTheory

namespace ComplexShiftLimits.Companion.DivisorPosteriorData

open OrdinaryV89
open CodingDrawsSpec (auxiliaryLaw marksLaw singleMarkLaw uniformUnit)

noncomputable section

abbrev unitCutoff : DivisorPosteriorDataSpec.unitCutoffType := DivisorPosteriorDataSpec.unitCutoff
abbrev positiveScale : DivisorPosteriorDataSpec.positiveScaleType :=
  DivisorPosteriorDataSpec.positiveScale

abbrev sample : DivisorPosteriorDataSpec.sampleType := @DivisorPosteriorDataSpec.sample
abbrev joint : DivisorPosteriorDataSpec.jointType := @DivisorPosteriorDataSpec.joint
abbrev sampleLaw : DivisorPosteriorDataSpec.sampleLawType := @DivisorPosteriorDataSpec.sampleLaw
abbrev scaledLaw : DivisorPosteriorDataSpec.scaledLawType := @DivisorPosteriorDataSpec.scaledLaw
abbrev densityEvent : DivisorPosteriorDataSpec.densityEventType := @DivisorPosteriorDataSpec.densityEvent
abbrev weight : DivisorPosteriorDataSpec.weightType := @DivisorPosteriorDataSpec.weight
abbrev totalWeight : DivisorPosteriorDataSpec.totalWeightType := @DivisorPosteriorDataSpec.totalWeight
abbrev posterior : DivisorPosteriorDataSpec.posteriorType := @DivisorPosteriorDataSpec.posterior

abbrev windowOffsetLaw : DivisorPosteriorDataSpec.windowOffsetLawType :=
  DivisorPosteriorDataSpec.windowOffsetLaw
abbrev drawLaw : DivisorPosteriorDataSpec.drawLawType := @DivisorPosteriorDataSpec.drawLaw
abbrev markedJoint : DivisorPosteriorDataSpec.markedJointType := @DivisorPosteriorDataSpec.markedJoint

abbrev PoolPrime : DivisorPosteriorDataSpec.PoolPrimeType := DivisorPosteriorDataSpec.PoolPrime
abbrev eligiblePrimes : DivisorPosteriorDataSpec.eligiblePrimesType :=
  DivisorPosteriorDataSpec.eligiblePrimes
abbrev hitPrimes : DivisorPosteriorDataSpec.hitPrimesType := DivisorPosteriorDataSpec.hitPrimes
abbrev originPrimes : DivisorPosteriorDataSpec.originPrimesType := DivisorPosteriorDataSpec.originPrimes
abbrev markAverage : DivisorPosteriorDataSpec.markAverageType := @DivisorPosteriorDataSpec.markAverage
abbrev hitWeight : DivisorPosteriorDataSpec.hitWeightType := DivisorPosteriorDataSpec.hitWeight
abbrev originWeight : DivisorPosteriorDataSpec.originWeightType := DivisorPosteriorDataSpec.originWeight
abbrev offOriginWeight : DivisorPosteriorDataSpec.offOriginWeightType :=
  DivisorPosteriorDataSpec.offOriginWeight
abbrev rowWeight : DivisorPosteriorDataSpec.rowWeightType := DivisorPosteriorDataSpec.rowWeight

theorem markedJointProduct : DivisorPosteriorDataSpec.markedJointProductStatement := by
  intro Ω _ P H C₀ D₀ b
  have sampleMeasurable : Measurable (sample P b) := by
    apply Measurable.prodMk _ measurable_snd
    exact measurable_from_prod_countable_left fun d => P.measurable_D (positiveScale (b * d))
  let : IsFiniteMeasure (singleMarkLaw H D₀) := by
    constructor
    simp [singleMarkLaw, uniformUnit, Real.volume_Ioo, ENNReal.add_lt_top]
  let : IsFiniteMeasure (marksLaw H C₀ D₀) := by
    unfold marksLaw
    infer_instance
  let : IsFiniteMeasure windowOffsetLaw :=
    Real.isFiniteMeasure_restrict_Ico 0 1
  simpa [CodingPosteriorSpec.joint]
    using (Measure.map_prod_map ((P.M unitCutoff).prod (auxiliaryLaw H))
      ((marksLaw H C₀ D₀).prod windowOffsetLaw) sampleMeasurable measurable_id).symm

theorem memHitPrimes : DivisorPosteriorDataSpec.memHitPrimesStatement :=
  CodingHits.memHitPrimes

theorem hitPrimesZero : DivisorPosteriorDataSpec.hitPrimesZeroStatement :=
  CodingHits.hitPrimesZero

theorem hitWeightZero : DivisorPosteriorDataSpec.hitWeightZeroStatement :=
  CodingHits.hitWeightZero

theorem rowWeightSplit : DivisorPosteriorDataSpec.rowWeightSplitStatement :=
  CodingHits.rowWeightSplit

end

end ComplexShiftLimits.Companion.DivisorPosteriorData
