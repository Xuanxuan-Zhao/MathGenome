import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SineOperator
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology
namespace FourVolumeAnalysis.AN02

theorem sineOp_lipschitz : LipschitzWith 1 sineOp := by
  refine LipschitzWith.of_dist_le_mul fun u w => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact (Real.abs_sin_sub_sin_le (u t) (w t)).trans
    (ContinuousMap.norm_coe_le_norm (u - w) t)

theorem cosMultiplier_norm (u : VolterraSpace) : ‖cosMultiplier u‖ ≤ 1 := by
  unfold cosMultiplier
  refine (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans ?_
  exact (ContinuousMap.norm_le _ zero_le_one).2 fun t => Real.abs_cos_le_one (u t)

theorem cosMultiplier_sub (u w : VolterraSpace) :
    ‖cosMultiplier u - cosMultiplier w‖ ≤ ‖u - w‖ := by
  unfold cosMultiplier
  rw [← map_sub]
  refine (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans ?_
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact (Real.abs_cos_sub_cos_le (u t) (w t)).trans
    (ContinuousMap.norm_coe_le_norm (u - w) t)

private theorem scalar_remainder (x h : ℝ) :
    ‖Real.sin (x + h) - Real.sin x - Real.cos x * h‖ ≤ ‖h‖ ^ 2 / 2 := by
  let f := fun t : ℝ => Real.sin (x + t * h) - Real.sin x - Real.cos x * (t * h)
  let d := fun t : ℝ => (Real.cos (x + t * h) - Real.cos x) * h
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have ht := (hasDerivAt_id' t).mul_const h
    dsimp [f, d]
    convert ((((ht.const_add x).sin).sub_const (Real.sin x)).sub
      (ht.const_mul (Real.cos x))) using 1
    ring
  have hB (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 * h ^ 2 / 2) (t * h ^ 2) t := by
    convert (((hasDerivAt_id' t).pow 2).mul_const (h ^ 2)).div_const 2 using 1
    norm_num
    ring
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖d t‖ ≤ t * h ^ 2 := by
    unfold d
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (abs_nonneg h)).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1, mul_assoc, ← sq, sq_abs]
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := d) (a := 0) (b := 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [f]) hB hb (right_mem_Icc.mpr zero_le_one)
  simpa [f, Real.norm_eq_abs, sq_abs] using H

theorem sineOp_remainder (u v : VolterraSpace) :
    ‖sineOp (u + v) - sineOp u - cosMultiplier u v‖ ≤ ‖v‖ ^ 2 / 2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  refine (scalar_remainder (u t) (v t)).trans ?_
  gcongr
  exact ContinuousMap.norm_coe_le_norm v t

theorem sineOp_hasFDerivAt (u : VolterraSpace) : HasFDerivAt sineOp (cosMultiplier u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : VolterraSpace) hε] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  refine (sineOp_remainder u v).trans ?_
  nlinarith [norm_nonneg v]

theorem sineOp_contDiff : ContDiff ℝ 1 sineOp := by
  have h : LipschitzWith 1 cosMultiplier := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact cosMultiplier_sub u w
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨cosMultiplier, h.continuous, sineOp_hasFDerivAt⟩

end FourVolumeAnalysis.AN02
