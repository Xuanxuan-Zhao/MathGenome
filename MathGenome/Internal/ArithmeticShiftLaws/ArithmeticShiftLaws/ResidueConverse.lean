import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueConverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueErgodic
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Realize
import Batteries.Tactic.OpenPrivate

open MeasureTheory ShiftLimits.ProcessSpec
open scoped ENNReal

namespace ArithmeticShiftLaws

noncomputable section

open private addEmpty continuous_addEmpty sampledJoint sampledJoint_fst sampledJoint_products
  sampledJoint_unique sampledJoint_snd_apply pathKernel measurable_shiftedK from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueErgodic

private theorem observationLaw_sampledJoint_comp
    {B C E : Type*} [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    (μ : ProbabilityMeasure B) {f : B → C} (hf : Measurable f)
    (K : C → Path (ProbabilityMeasure E)) (hK : ∀ i, Measurable (fun c => K c i)) :
    ModelSpec.observationLaw (sampledJoint μ (K ∘ f) (fun i => (hK i).comp hf)) =
      ModelSpec.observationLaw (sampledJoint (μ.map f) K hK) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [sampledJoint_snd_apply _ _ _ hs, sampledJoint_snd_apply _ _ _ hs,
    ProbabilityMeasure.toMeasure_map, lintegral_map ((pathKernel K hK).measurable_coe hs) hf]
  rfl

theorem deterministicResidueRealization :
    ResidueConverseSpec.deterministicResidueRealizationStatement := by
  intro r law d hlaw
  refine ⟨(residueSamplingErgodic.{0, 0} law hlaw).1, ?_⟩
  obtain ⟨k, P, hP, rfl⟩ := hlaw
  let I := PEmpty.{1}
  let μ : BackgroundSpec.Law I := ResidueSpecs.residuePositionLawValue.map addEmpty
  let κ : BackgroundSpec.Site I → ProbabilityMeasure (Fin r → ℂ) := ModelSpec.residueKernel k
  let K (z : ResidueSpecs.profiniteIntValue) (i : ℤ) := k (ResidueSpecs.translateValue i z)
  have hK (i : ℤ) : Measurable (fun z => K z i) := measurable_shiftedK hP.1 i
  let Q : ModelSpec.JointLaw I (Fin r → ℂ) :=
    sampledJoint μ (K ∘ Prod.fst) (fun i => (hK i).comp measurable_fst)
  have hμ : BackgroundSpec.IsAllowedBackground μ := emptyFrequencyBackground
  have hQ : ModelSpec.isModelJoint μ κ Q :=
    ⟨hμ, hP.1.comp measurable_fst, sampledJoint_fst _ _ _, sampledJoint_products _ _ _⟩
  have hbase : μ.map Prod.fst = P.map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hP.2.1]
    change ((ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue).map addEmpty).map
      Prod.fst = ResidueSpecs.haarValue
    rw [Measure.map_map measurable_fst continuous_addEmpty.measurable]
    change (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue).map Prod.fst = _
    have : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
      ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hobs : ModelSpec.observationLaw Q = ModelSpec.observationLaw P := by
    change ModelSpec.observationLaw (sampledJoint μ (K ∘ Prod.fst) _) = _
    rw [observationLaw_sampledJoint_comp μ measurable_fst K hK, hbase]
    exact congrArg ModelSpec.observationLaw (sampledJoint_unique hK hP.2.2).symm
  obtain ⟨N, t, hbackground⟩ := hμ
  obtain ⟨φ, X, _, hN, hphase, _, hlimit⟩ :=
    deterministicRealization r N t μ κ Q d hbackground hQ
  exact ⟨N ∘ φ, X, hN, hphase, hobs ▸ hlimit⟩

end

end ArithmeticShiftLaws
