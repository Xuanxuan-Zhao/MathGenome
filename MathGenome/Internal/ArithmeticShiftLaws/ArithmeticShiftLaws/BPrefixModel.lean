import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ArithmeticShiftLaws.BPrefixModel

noncomputable section

open OrdinaryV89
open ComplexShiftLimits.Companion

abbrev BorelPresentation : PrefixModelSpec.borelPresentationType :=
  CodingModelSpec.BorelPresentation
abbrev Cutoff : PrefixModelSpec.cutoffType := CodingModelSpec.Cutoff
abbrev scaleCutoff : PrefixModelSpec.scaleCutoffType := CodingModelSpec.scaleCutoff
abbrev uniformPrefix : PrefixModelSpec.uniformPrefixType := CodingModelSpec.uniformPrefix

/-- The Borel data, consistent prefix laws, shift, and dilations. -/
abbrev PrefixData : PrefixModelSpec.prefixDataType := CodingModelSpec.PrefixData

/-- The prefix model with both a measurable inverse on each phase and the dilation law. -/
abbrev PrefixModel : PrefixModelSpec.prefixModelType := CodingModelSpec.PrefixModel

abbrev DilationInverse : PrefixModelSpec.dilationInverseType :=
  @CodingModelSpec.PrefixData.DilationInverse
abbrev cutoffEvent : PrefixModelSpec.cutoffEventType := @CodingModelSpec.PrefixData.cutoffEvent
abbrev phase : PrefixModelSpec.phaseType := @CodingModelSpec.PrefixData.phase

/-- The reference law for the common completion of the prefix fields. -/
abbrev reference : PrefixModelSpec.referenceType := @CodingModelSpec.PrefixData.reference
abbrev completedSpace : PrefixModelSpec.completedSpaceType :=
  @CodingModelSpec.PrefixData.completedSpace
abbrev invariant : PrefixModelSpec.invariantType := @CodingModelSpec.PrefixData.invariant
abbrev lowPrimeInformation : PrefixModelSpec.lowPrimeInformationType :=
  @CodingModelSpec.PrefixData.lowPrimeInformation
abbrev Readable : PrefixModelSpec.readableType := @CodingModelSpec.PrefixData.Readable
abbrev expectation : PrefixModelSpec.expectationType := @CodingModelSpec.PrefixData.expectation

abbrev Observable : PrefixModelSpec.observableType := @CodingObservableSpec.Observable
abbrev shift : PrefixModelSpec.shiftType := @CodingObservableSpec.shift
abbrev letter : PrefixModelSpec.letterType := @CodingObservableSpec.letter
abbrev word : PrefixModelSpec.wordType := @CodingObservableSpec.word

/-- The position law is normalized Lebesgue measure on the half-open prefix. -/
theorem normalizedPrefix : BPrefixModelSpecs.normalizedPrefixStatement := by
  intro t
  simp only [CodingModelSpec.uniformPrefix, ProbabilityTheory.cond, Real.volume_Ioc, sub_zero]

theorem jointLaw : BPrefixModelSpecs.jointLawStatement := by
  intro Ω _ P t
  change Measure.map (fun x => (P.u x, P.z x)) (P.M t) = (uniformPrefix t).prod residueHaar
  exact P.joint_law t

/-- The prime-local coordinates are mutually independent at every prefix. -/
theorem primeIndependence : BPrefixModelSpecs.primeIndependenceStatement := by
  intro Ω _ P t
  let := P.probability t
  let : IsProbabilityMeasure (uniformPrefix t) := by
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr t.property).ne'
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
  have hResidue : (P.M t).map P.z = residueHaar := by
    rw [show P.z = Prod.snd ∘ (fun x => (P.u x, P.z x)) from rfl,
      ← Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z), jointLaw P t]
    exact (measurePreserving_snd (μ := uniformPrefix t) (ν := residueHaar)).map_eq
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p => (measurable_pi_apply p).comp P.measurable_z)).mpr
  change (P.M t).map P.z = Measure.infinitePi (fun p => (P.M t).map (fun x => P.z x p))
  rw [hResidue]
  unfold residueHaar ComplexShiftLimits.ResidueSpec.residueHaar OrdinaryV89.ProfiniteInt.haar
  congr 1
  funext p
  rw [show (fun x => P.z x p) = (fun z : ProfiniteInt => z p) ∘ P.z from rfl,
    ← Measure.map_map (measurable_pi_apply p) P.measurable_z, hResidue]
  exact (Measure.infinitePi_map_eval
    (fun q : Nat.Primes => @LocalUniformity.Compatible.haar q.val ⟨q.property⟩) p).symm

theorem phaseDivisibility : BPrefixModelSpecs.phaseDivisibilityStatement := by
  intro Ω _ P a
  let : NeZero a.val := ⟨a.property.ne'⟩
  change P.phase a = {x | divides a.val (P.z x)}
  rfl

theorem standardBorel : BPrefixModelSpecs.standardBorelStatement := CodingModel.standardBorel

theorem phaseMeasurable : BPrefixModelSpecs.phaseMeasurableStatement :=
  CodingModel.measurable_phase

theorem referenceProbability : BPrefixModelSpecs.referenceProbabilityStatement :=
  CodingModel.reference_probability

theorem prefixAbsolutelyContinuous : BPrefixModelSpecs.prefixAbsolutelyContinuousStatement :=
  CodingModel.prefix_absolutelyContinuous

theorem informationLeCompleted : BPrefixModelSpecs.informationLeCompletedStatement :=
  CodingModel.information_le_completed

theorem shiftPreserves : BPrefixModelSpecs.shiftPreservesStatement :=
  CodingObservable.shift_preserves

theorem letterProperties : BPrefixModelSpecs.letterPropertiesStatement :=
  CodingObservable.letter_properties

theorem wordProperties : BPrefixModelSpecs.wordPropertiesStatement :=
  CodingObservable.word_properties

theorem dilationIdentities : BPrefixModelSpecs.dilationIdentitiesStatement :=
  CodingObservable.dilation_identities

theorem borelObservableVersion : BPrefixModelSpecs.borelObservableVersionStatement :=
  CodingObservable.borel_observable_version

theorem simultaneousVersions : BPrefixModelSpecs.simultaneousVersionsStatement :=
  CodingObservable.simultaneous_versions

end

end ArithmeticShiftLaws.BPrefixModel
