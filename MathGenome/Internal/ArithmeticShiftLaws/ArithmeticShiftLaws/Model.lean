import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Background

open MeasureTheory
open ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws

noncomputable section

abbrev ModelJointLaw := @ModelSpec.JointLaw
abbrev modelSiteLaws := @ModelSpec.siteLaws
abbrev HasSamplingProducts := @ModelSpec.hasSamplingProducts
abbrev IsModelJoint := @ModelSpec.isModelJoint
abbrev modelObservationLaw := @ModelSpec.observationLaw
abbrev expandedModelJointLaw := @ModelSpec.expandedJointLaw

abbrev IsModelLaw.{u, v} := @ModelSpec.isModelLaw.{u, v}
abbrev residueModelKernel := @ModelSpec.residueKernel
abbrev IsResidueModelJoint := @ModelSpec.isResidueModelJoint
abbrev IsResidueModelLaw := @ModelSpec.isResidueModelLaw

theorem measurableKernelIff : ModelSpec.measurableKernelIffStatement := by
  intro B E _ _ κ
  constructor
  · intro h s hs
    exact (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp h)
  · intro h
    exact (Measure.measurable_of_measurable_coe _ h).subtype_mk

theorem expandedJointMarginals : ModelSpec.expandedJointMarginalsStatement := by
  intro I E _ joint
  have hexpand : Measurable (fun (x : BackgroundPoint I × Path E) h =>
      (expandBackground x.1 h, x.2 h)) :=
    Measurable.of_eval fun h =>
      (((measurable_pi_apply h).comp measurableExpandBackground).comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd)
  have hfst : Measurable (fun (x : Path (BackgroundSite I × E)) h => (x h).1) :=
    Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
  have hsnd : Measurable (fun (x : Path (BackgroundSite I × E)) h => (x h).2) :=
    Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
  constructor
  · unfold firstProcessMarginal ModelSpec.expandedJointLaw BackgroundSpec.expandedBackgroundLaw
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hfst hexpand, Measure.map_map measurableExpandBackground measurable_fst]
    rfl
  · unfold secondProcessMarginal ModelSpec.expandedJointLaw ModelSpec.observationLaw
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hsnd hexpand]
    rfl

end

end ArithmeticShiftLaws
