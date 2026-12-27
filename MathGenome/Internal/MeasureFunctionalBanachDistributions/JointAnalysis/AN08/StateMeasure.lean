import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.StateMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory Set CompactlySupportedContinuousMap
open scoped CompactlySupported
universe u
namespace JointAnalysis.AN08.StateMeasure

theorem compactStates : Spec.compactStates.{u} := by
  intro K _ _ _
  have ball : IsCompact {L : WeakDual ℝ C(K, ℝ) | ‖WeakDual.toStrongDual L‖ ≤ 1} := by
    simpa only [Metric.closedBall, Set.preimage_ofPred_eq, dist_zero_right] using
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(K, ℝ)) 1
  have pos : IsClosed {L : WeakDual ℝ C(K, ℝ) |
      ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (WeakDual.eval_continuous f)
  exact ball.inter_right ((isClosed_eq (WeakDual.eval_continuous (1 : C(K, ℝ)))
    continuous_const).inter pos)

theorem emptyStates : Spec.emptyStates.{u} := by
  intro K _ _ _ _
  apply Set.eq_empty_of_forall_notMem
  intro L h
  have he : (1 : C(K, ℝ)) = 0 := by ext x; exact isEmptyElim x
  have h1 := h.2.1
  rw [he, map_zero] at h1
  exact zero_ne_one h1

theorem representState : Spec.representState.{u} := by
  intro K _ _ _ _ _ L hL
  let F : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => map_add L f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => map_smul L c f.toContinuousMap }
  let Λ := PositiveLinearMap.mk₀ F (fun f hf => hL.2.2 f.toContinuousMap hf)
  let μ := RealRMK.rieszMeasure Λ
  have rep (f : C(K, ℝ)) : Integrable f μ ∧ L f = ∫ x, f x ∂μ :=
    ⟨(continuousMapEquiv f).integrable,
      (RealRMK.integral_rieszMeasure Λ (continuousMapEquiv f)).symm⟩
  have mass : (μ univ).toReal = 1 := by
    have h := (rep 1).2.symm.trans hL.2.1
    simpa [integral_const, Measure.real] using h
  have prob : IsProbabilityMeasure μ := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), mass, ENNReal.ofReal_one]
  exact ⟨μ, prob, inferInstance, inferInstance, rep⟩

end JointAnalysis.AN08.StateMeasure
