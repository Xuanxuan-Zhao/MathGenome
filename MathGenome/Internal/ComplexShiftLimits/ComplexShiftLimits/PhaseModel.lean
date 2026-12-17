import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits

noncomputable section

abbrev PhaseModelData := PhaseModelSpec.PhaseModelData
namespace PhaseModelData
export PhaseModelSpec.PhaseModelData (haar fixed moving)
end PhaseModelData

abbrev phaseModelRootOrder := PhaseModelSpec.phaseModelRootOrder
abbrev fixedPhaseCentre := PhaseModelSpec.fixedPhaseCentre
abbrev IsAdmissiblePhaseModel := PhaseModelSpec.IsAdmissiblePhaseModel
abbrev poweredPhaseWord := PhaseModelSpec.poweredPhaseWord
abbrev poweredPhaseMarkedLaw := PhaseModelSpec.poweredPhaseMarkedLaw
abbrev liftMarkedPhase := PhaseModelSpec.liftMarkedPhase
abbrev phaseModelMarkedLaw := PhaseModelSpec.phaseModelMarkedLaw
abbrev phaseModelLaw := PhaseModelSpec.phaseModelLaw

theorem measurablePoweredPhaseSample : PhaseModelSpec.measurablePoweredPhaseSampleStatement := by
  intro χ w
  refine measurable_fst.prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk ?_)
  apply Measurable.of_eval
  intro h
  exact (((measurable_pi_apply h).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
    ((measurable_pi_apply h).comp (measurable_snd.comp
      (measurable_fst.comp measurable_snd)))).mul
    ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))

private theorem measurableMarks :
    Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => (x.1, x.2.1)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private theorem measurableObserved :
    Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
  measurable_snd.comp measurable_snd

private theorem measurableMarkReassoc :
    Measurable (fun x : (ProfiniteInt × ℝ) × PhaseModelSpec.PhasePath => (x.1.1, x.1.2, x.2)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private def markedRootProduct (r : Positive) :
    Kernel PhaseModelSpec.MarkedPhaseSample ((ProfiniteInt × ℝ) × PhaseModelSpec.PhasePath) :=
  Kernel.deterministic (fun x => (x.1, x.2.1)) measurableMarks ×ₖ
    (NoiseSpec.rootProcessKernel r).comap (fun x => x.2.2) measurableObserved

theorem liftMarkedPhaseMarks : PhaseModelSpec.liftMarkedPhaseMarksStatement := by
  intro r μ
  apply Subtype.ext
  change ((markedRootProduct r).map (fun x => (x.1.1, x.1.2, x.2)) ∘ₘ
    (μ : Measure PhaseModelSpec.MarkedPhaseSample)).map (fun x => (x.1, x.2.1)) =
    (μ : Measure PhaseModelSpec.MarkedPhaseSample).map (fun x => (x.1, x.2.1))
  rw [Measure.map_comp _ _ measurableMarks,
    ← Kernel.map_comp_right _ measurableMarkReassoc measurableMarks]
  change ((markedRootProduct r).map Prod.fst ∘ₘ (μ : Measure PhaseModelSpec.MarkedPhaseSample)) = _
  rw [← Kernel.fst_eq, markedRootProduct, Kernel.fst_prod, Measure.deterministic_comp_eq_map]

theorem liftMarkedPhaseObserved : PhaseModelSpec.liftMarkedPhaseObservedStatement := by
  intro r μ
  apply Subtype.ext
  change ((markedRootProduct r).map (fun x => (x.1.1, x.1.2, x.2)) ∘ₘ
    (μ : Measure PhaseModelSpec.MarkedPhaseSample)).map (fun x => x.2.2) =
    NoiseSpec.rootProcessKernel r ∘ₘ (μ : Measure PhaseModelSpec.MarkedPhaseSample).map (fun x => x.2.2)
  rw [Measure.map_comp _ _ measurableObserved,
    ← Kernel.map_comp_right _ measurableMarkReassoc measurableObserved]
  change ((markedRootProduct r).map Prod.snd ∘ₘ (μ : Measure PhaseModelSpec.MarkedPhaseSample)) = _
  rw [← Kernel.snd_eq, markedRootProduct, Kernel.snd_prod, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

end
end ComplexShiftLimits
