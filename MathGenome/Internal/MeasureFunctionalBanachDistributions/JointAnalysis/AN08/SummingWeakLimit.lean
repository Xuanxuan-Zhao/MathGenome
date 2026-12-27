import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingWeakLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_04
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace JointAnalysis.AN08.Summing
open ExpandedFA.P1 C12DualPairSpec Filter MeasureTheory
open scoped Topology
universe u v

theorem tendsto_of_weak
    {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] {p : ℝ} (hp : 1 ≤ p)
    (T : X →L[𝕜] Y) (hT : AbsolutelySumming p T) (s : ℕ → X) (x : X)
    (hs : Tendsto s atTop (@nhds X (DualPairTopologyValue 𝕜 X (X →L[𝕜] 𝕜)
        (topDualPairing 𝕜 X)) x)) :
    Tendsto (fun n => T (s n)) atTop (𝓝 (T x)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let K := {φ : WeakDual 𝕜 X | ‖φ.toStrongDual‖ ≤ 1}
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨c, μ, _, _, _, hμ, _, hdom⟩ :=
    (Pietsch.domination (K := K) (NormingSet.fullBall 𝕜 X) hp T).1.mp hT
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨B, _, hB⟩ := AN07.C06_04.bounded 𝕜 X s x hs
  let F (n : ℕ) (φ : K) := ‖φ.val (s n - x)‖ ^ p
  have hlim (φ : K) : Tendsto (fun n => F n φ) atTop (𝓝 0) := by
    have ht := C12BoundedSequences.weak_evaluation_tendsto 𝕜 X s x hs φ.val.toStrongDual
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp ht).rpow_const (Or.inr hp0.le)
    rw [Real.zero_rpow hp0.ne'] at h
    simp only [F, map_sub]
    exact h
  have hint : Tendsto (fun n => ∫ φ, F n φ ∂μ) atTop (𝓝 0) := by
    have hm (n : ℕ) : Continuous (F n) :=
      ((WeakDual.eval_continuous (s n - x)).comp continuous_subtype_val).norm.rpow_const
        (fun _ => Or.inr hp0.le)
    have hb (n : ℕ) (φ : K) : ‖F n φ‖ ≤ (B + ‖x‖) ^ p := by
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
      exact (φ.val.toStrongDual.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) φ.property).trans
          ((norm_sub_le _ _).trans (add_le_add_left (hB n) _)))
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0 : ℝ))
        (fun _ => (B + ‖x‖) ^ p) (fun n => (hm n).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  have hr : 0 < 1 / p := one_div_pos.mpr hp0
  have hu := (hint.rpow_const (Or.inr hr.le)).const_mul c
  rw [Real.zero_rpow hr.ne', mul_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hu
  rw [← map_sub]
  exact hdom _

end JointAnalysis.AN08.Summing
