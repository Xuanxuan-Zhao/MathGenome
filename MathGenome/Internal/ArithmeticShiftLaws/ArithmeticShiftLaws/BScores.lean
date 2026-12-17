import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorPosteriorData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreDraws

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArithmeticShiftLaws.BScores

noncomputable section

universe u

open OrdinaryV89 ComplexShiftLimits.Companion BScoresSpecs

abbrev AllowedParameters : allowedParametersType := @allowedParametersValue
abbrev logHeight : logHeightType := @logHeightValue
abbrev logLogHeight : logLogHeightType := @logLogHeightValue
abbrev markProbability : markProbabilityType := @markProbabilityValue
abbrev walkLength : walkLengthType := @walkLengthValue
abbrev bins : binsType := @binsValue
abbrev binPrimes : binPrimesType := @binPrimesValue
abbrev pool : poolType := @poolValue
abbrev binCount : binCountType := @binCountValue
abbrev binSize : binSizeType := @binSizeValue
abbrev binLaw : binLawType := @binLawValue
abbrev primeLawInBin : primeLawInBinType := @primeLawInBinValue
abbrev stepLaw : stepLawType := @stepLawValue
abbrev stepsLaw : stepsLawType := @stepsLawValue
abbrev multiplier : multiplierType := @multiplierValue
abbrev multiplierLaw : multiplierLawType := @multiplierLawValue
abbrev AdmissibleMultiplier : admissibleMultiplierType := @admissibleMultiplierValue
abbrev auxiliaryCount : auxiliaryCountType := @auxiliaryCountValue
abbrev auxiliaryPrimes : auxiliaryPrimesType := @auxiliaryPrimesValue
abbrev auxiliaryFactors : auxiliaryFactorsType := @auxiliaryFactorsValue
abbrev auxiliaryNormalizer : auxiliaryNormalizerType := @auxiliaryNormalizerValue
abbrev auxiliaryLaw : auxiliaryLawType := @auxiliaryLawValue
abbrev uniformUnit : uniformUnitType := @uniformUnitValue
abbrev singleMarkLaw : singleMarkLawType := @singleMarkLawValue
abbrev Marks : marksType := @marksValue
abbrev marksLaw : marksLawType := @marksLawValue
abbrev jointLaw : jointLawType := @jointLawValue
abbrev valuationNat : valuationNatType := @valuationNatValue
abbrev score : scoreType := @scoreValue
abbrev totalValuation : totalValuationType := @totalValuationValue
abbrev totalValuationAtLeastOne : totalValuationAtLeastOneType := @totalValuationAtLeastOneValue
abbrev FiniteValuationDomain : finiteValuationDomainType := @finiteValuationDomainValue

abbrev unitCutoff : unitCutoffType := @unitCutoffValue
abbrev positiveScale : positiveScaleType := @positiveScaleValue
abbrev sample : sampleType := @sampleValue
abbrev joint : jointType := @jointValue
abbrev sampleLaw : sampleLawType := @sampleLawValue
abbrev scaledLaw : scaledLawType := @scaledLawValue
abbrev densityEvent : densityEventType := @densityEventValue
abbrev weight : weightType := @weightValue
abbrev totalWeight : totalWeightType := @totalWeightValue
abbrev posterior : posteriorType := @posteriorValue

abbrev windowOffsetLaw : windowOffsetLawType := @windowOffsetLawValue
abbrev drawLaw : drawLawType := @drawLawValue
abbrev markedJoint : markedJointType := @markedJointValue

abbrev PoolPrime : poolPrimeType := @poolPrimeValue
abbrev eligiblePrimes : eligiblePrimesType := @eligiblePrimesValue
abbrev hitPrimes : hitPrimesType := @hitPrimesValue
abbrev originPrimes : originPrimesType := @originPrimesValue
abbrev markAverage : markAverageType := @markAverageValue
abbrev hitWeight : hitWeightType := @hitWeightValue
abbrev originWeight : originWeightType := @originWeightValue
abbrev offOriginWeight : offOriginWeightType := @offOriginWeightValue
abbrev rowWeight : rowWeightType := @rowWeightValue

theorem memBins : memBinsStatement :=
  CodingDraws.memBins

theorem memBinPrimes : memBinPrimesStatement :=
  CodingDraws.memBinPrimes

theorem memAuxiliaryPrimes : memAuxiliaryPrimesStatement :=
  CodingDraws.memAuxiliaryPrimes

theorem auxiliaryFactor : auxiliaryFactorStatement :=
  ScoreDraws.auxiliaryFactor

theorem auxiliaryLawSingleton : auxiliaryLawSingletonStatement :=
  CodingDraws.auxiliaryLawSingleton

theorem multiplierLawZero : multiplierLawZeroStatement :=
  CodingDraws.multiplierLawZero

theorem singleMarkLawZero : singleMarkLawZeroStatement :=
  CodingDraws.singleMarkLawZero

theorem singleMarkLawPositive : singleMarkLawPositiveStatement :=
  CodingDraws.singleMarkLawPositive

theorem markedJointProduct : markedJointProductStatement.{u} :=
  DivisorPosteriorData.markedJointProduct

theorem hitPrimesZero : hitPrimesZeroStatement :=
  DivisorPosteriorData.hitPrimesZero

theorem hitWeightZero : hitWeightZeroStatement :=
  DivisorPosteriorData.hitWeightZero

theorem rowWeightSplit : rowWeightSplitStatement :=
  DivisorPosteriorData.rowWeightSplit

theorem positiveScaleVal : positiveScaleValStatement := by
  intro n hn
  exact max_eq_right hn

theorem weightFormula : weightFormulaStatement := by
  classical
  intro Ω _ P H b y d hd
  have hphase : y ∈ P.phase (positiveScale d) ↔ ResidueSpecs.dividesValue d (P.z y) := by
    have hs : positiveScale d = ⟨d, Nat.pos_of_ne_zero hd.out⟩ :=
      Subtype.ext (positiveScaleVal d (Nat.pos_of_ne_zero hd.out))
    rw [hs]
    rfl
  unfold weightValue DivisorPosteriorDataSpec.weight CodingPosteriorSpec.weight
  simp only [hphase]

theorem memHitPrimes : memHitPrimesStatement :=
  DivisorPosteriorData.memHitPrimes

theorem valuationNatEq : valuationNatEqStatement := by
  intro p z
  rfl

theorem finiteValuationsHaar : finiteValuationsHaarStatement :=
  ScoreDraws.finiteValuationDomain

theorem finiteValuationsPrefix : finiteValuationsPrefixStatement := by
  intro Ω _ P t
  have ht : IsProbabilityMeasure (BPrefixModel.uniformPrefix t) := by
    change IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Ioc 0 t.val))
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr t.property).ne'
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
  have hmap : (P.M t).map P.z = ResidueSpecs.haarValue := by
    rw [show P.z = Prod.snd ∘ (fun x => (P.u x, P.z x)) from rfl,
      ← Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z),
      BPrefixModel.jointLaw P t]
    exact (measurePreserving_snd (μ := BPrefixModel.uniformPrefix t)
      (ν := ResidueSpecs.haarValue)).map_eq
  apply ae_of_ae_map P.measurable_z.aemeasurable
  rw [hmap]
  exact finiteValuationsHaar

private theorem measurableSet_finiteValuations :
    MeasurableSet {z | FiniteValuationDomain z} := by
  change MeasurableSet {z : ProfiniteInt | ∀ (i : ℤ) (p : Nat.Primes),
    (z + (i : ProfiniteInt)) p ≠ 0}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun p => ?_
  change MeasurableSet ((fun z : ProfiniteInt => (z + (i : ProfiniteInt)) p) ⁻¹' {0}ᶜ)
  exact (measurableSet_singleton _).compl.preimage
    ((measurable_pi_apply p).comp (measurable_id.add measurable_const))

theorem finiteValuationsDilation : finiteValuationsDilationStatement := by
  intro Ω _ P t a
  change CodingModelSpec.PrefixModel Ω at P
  change CodingModelSpec.Cutoff at t
  refine (ae_map_iff (P.measurable_D a).aemeasurable
    (measurableSet_finiteValuations.preimage P.measurable_z)).mp ?_
  rw [P.dilation_law]
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (finiteValuationsPrefix P.toPrefixData (BPrefixModel.scaleCutoff a t))

end

end ArithmeticShiftLaws.BScores
