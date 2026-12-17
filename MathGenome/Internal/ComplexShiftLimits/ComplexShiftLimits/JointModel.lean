import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeKernel
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits

noncomputable section

abbrev JointModelData := JointModelSpec.JointModelData
namespace JointModelData
export JointModelSpec.JointModelData (mk)
end JointModelData

abbrev jointFixedCentre := @JointModelSpec.jointFixedCentre
abbrev IsUnnormalizedJointModel := @JointModelSpec.IsUnnormalizedJointModel
abbrev IsAdmissibleJointModel := @JointModelSpec.IsAdmissibleJointModel
abbrev JointLowerAngles := @JointModelSpec.JointLowerAngles
abbrev jointLowerAngleLaw := @JointModelSpec.jointLowerAngleLaw
abbrev jointNoiseEmbedding := @JointModelSpec.jointNoiseEmbedding
abbrev jointNoiseLaw := @JointModelSpec.jointNoiseLaw
abbrev jointPhaseWord := @JointModelSpec.jointPhaseWord
abbrev jointSignalWord := @JointModelSpec.jointSignalWord
abbrev JointModelSample := @JointModelSpec.JointModelSample
abbrev jointModelInputLaw := @JointModelSpec.jointModelInputLaw
abbrev jointProjectedSample := @JointModelSpec.jointProjectedSample
abbrev jointProjectedMarkedLaw := @JointModelSpec.jointProjectedMarkedLaw
abbrev liftJointMarked := @JointModelSpec.liftJointMarked
abbrev jointModelMarkedLaw := @JointModelSpec.jointModelMarkedLaw
abbrev jointModelLaw := @JointModelSpec.jointModelLaw

theorem measurableJointNoiseEmbedding : JointModelSpec.measurableJointNoiseEmbeddingStatement := by
  intro b l
  apply Measurable.of_eval
  intro i
  induction i using Fin.addCases with
  | left i =>
      simpa only [jointNoiseEmbedding, JointModelSpec.jointNoiseEmbedding, Fin.append_left] using
        (measurable_const : Measurable (fun _ : Torus l => (1 : Torus b) i))
  | right i =>
      simpa only [jointNoiseEmbedding, JointModelSpec.jointNoiseEmbedding, Fin.append_right] using
        (measurable_pi_apply i : Measurable (fun g : Torus l => g i))

theorem measurableJointProjectedSample : JointModelSpec.measurableJointProjectedSampleStatement := by
  intro s b l a
  refine measurable_fst.prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk ?_)
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : JointModelSample a =>
    (ResidueSpec.localFactorPath (a.χ i) (a.w i) x.1 h *
      jointPhaseWord a x.2.1.1 x.2.1.2 h i) * x.2.2 h i)
  refine Measurable.mul (Measurable.mul ?_ ?_)
    ((measurable_pi_apply i).comp ((measurable_pi_apply h).comp
      (measurable_snd.comp measurable_snd)))
  · exact (measurable_pi_apply h).comp ((measurableLocalFactorPath _ _).comp measurable_fst)
  · induction i using Fin.addCases with
    | left j =>
        simp only [jointPhaseWord, JointModelSpec.jointPhaseWord, Fin.append_left]
        exact (measurable_pi_apply h).comp ((measurable_fixedPhasePath _ _).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    | right j =>
        simp only [jointPhaseWord, JointModelSpec.jointPhaseWord, Fin.append_right]
        have hargs : Measurable (fun x : JointModelSample a => (x.2.1.1, x.2.1.2 j)) :=
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)).comp
            (measurable_fst.comp measurable_snd)
        exact (measurable_pi_apply h).comp
          ((measurable_polynomialPhasePath (a.degree j) (a.β j)).comp hargs)

open private samplingMarks measurableSamplingMarks attachWord measurableAttachWord
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel

private theorem measurableJointWord {m : ℕ} :
    Measurable (fun x : ProfiniteInt × ℝ × ShiftSpec.Path (Torus m) => x.2.2) :=
  measurable_snd.comp measurable_snd

private def markedLiftProduct {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (basis : Module.Basis (Fin m) ℤ Λ) :
    Kernel (ProfiniteInt × ℝ × ShiftSpec.Path (Torus m))
      ((ProfiniteInt × ℝ) × ShiftSpec.Path (Torus s)) :=
  Kernel.deterministic (@samplingMarks m) measurableSamplingMarks ×ₖ
    (torusLiftKernel basis).comap (fun x => x.2.2) measurableJointWord

theorem liftJointMarkedMarks : JointModelSpec.liftJointMarkedMarksStatement := by
  intro s m Λ basis μ
  apply Subtype.ext
  change ((markedLiftProduct basis).map (@attachWord s) ∘ₘ
    (μ : Measure _)).map (@samplingMarks s) = (μ : Measure _).map (@samplingMarks m)
  rw [Measure.map_comp _ _ measurableSamplingMarks,
    ← Kernel.map_comp_right _ measurableAttachWord measurableSamplingMarks]
  change (markedLiftProduct basis).map Prod.fst ∘ₘ (μ : Measure _) =
    (μ : Measure _).map (@samplingMarks m)
  rw [← Kernel.fst_eq, markedLiftProduct, Kernel.fst_prod, Measure.deterministic_comp_eq_map]

private theorem comp_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel B C) (μ : Measure A) {f : A → B}
    (hf : Measurable f) : κ.comap f hf ∘ₘ μ = κ ∘ₘ μ.map f := by
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

theorem liftJointMarkedObserved : JointModelSpec.liftJointMarkedObservedStatement := by
  intro s m Λ basis μ
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  have hlift : (JointModelSpec.liftJointMarked basis μ : Measure _) =
      (markedLiftProduct basis).map (@attachWord s) ∘ₘ (μ : Measure _) := rfl
  let f (x : ProfiniteInt × ℝ × ShiftSpec.Path (Torus m)) := x.2.2
  have hobserved : (LatticeKernelSpec.torusLiftLaw basis (μ.map f) : Measure _) =
      torusLiftKernel basis ∘ₘ (μ : Measure _).map f := rfl
  rw [hlift, hobserved]
  rw [Measure.map_comp _ _ (measurableJointWord (m := s)),
    ← Kernel.map_comp_right _ measurableAttachWord (measurableJointWord (m := s))]
  change (markedLiftProduct basis).map Prod.snd ∘ₘ (μ : Measure _) =
    torusLiftKernel basis ∘ₘ (μ : Measure _).map f
  rw [← Kernel.snd_eq, markedLiftProduct, Kernel.snd_prod]
  have heq := comp_comap (torusLiftKernel basis) (μ : Measure _) (f := f)
    (measurableJointWord (m := m))
  dsimp only [f] at heq ⊢
  exact heq

end

end ComplexShiftLimits
