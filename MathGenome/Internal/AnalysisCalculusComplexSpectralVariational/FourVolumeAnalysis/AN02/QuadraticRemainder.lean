import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.QuadraticRemainder
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_08
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set

namespace FourVolumeAnalysis.AN02

universe u v

theorem quadraticRemainder {P : Type u} {Y : Type v}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {c : P} {R k : ℝ} {f : P → Y} {D : P → P →L[ℝ] Y}
    (hf : ∀ x ∈ Metric.ball c R, HasFDerivAt f (D x) x)
    (hk : 0 ≤ k)
    (hD : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R, ‖D x - D y‖ ≤ k * ‖x - y‖)
    {p q : P} (hp : p ∈ Metric.ball c R) (hq : q ∈ Metric.ball c R) :
    ‖f q - f p - D p (q - p)‖ ≤ k / 2 * ‖p - q‖ ^ 2 := by
  let x : ℝ → P := fun t => p + t • (q - p)
  have hx : MapsTo x (Icc 0 1) (Metric.ball c R) :=
    fun _ ht => (convex_ball c R).add_smul_sub_mem hp hq ht
  have dx (t : ℝ) : HasDerivAt x (q - p) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (q - p)).const_add p)
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have hl : LipschitzOnWith ⟨k, hk⟩ D (Metric.ball c R) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb => hD a ha b hb
  let v : ℝ → Y := fun t => (D (x t) - D p) (q - p)
  have hv : ContinuousOn v (Icc 0 1) :=
    ((hl.continuousOn.comp hc.continuousOn hx).sub continuousOn_const).clm_apply
      continuousOn_const
  let g : ℝ → Y := fun t => f (x t) - t • D p (q - p)
  have dg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (v t) t := by
    have h := (hf _ (hx ht)).comp_hasDerivAt t (dx t)
    have dh := h.sub ((hasDerivAt_id' t).smul_const (D p (q - p)))
    rw [one_smul] at dh
    exact dh
  have hg : ContinuousOn g (Icc 0 1) :=
    fun t ht => (dg t ht).continuousAt.continuousWithinAt
  obtain ⟨_, _, _, hnorm, _, _, _, hft⟩ :=
    segmentFundamentalTheorem.2 zero_lt_one v hv
  have heq : f q - f p - D p (q - p) = ∫ t in (0 : ℝ)..1, v t := by
    rw [← hft g hg (fun t ht => dg t ⟨ht.1.le, ht.2.le⟩)]
    simp only [g, x, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
    abel
  rw [heq, norm_sub_rev p q]
  refine hnorm.trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, t * (k * ‖q - p‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hv.norm.intervalIntegrable_of_Icc zero_le_one)
        ((continuous_id'.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      calc
        _ ≤ ‖D (x t) - D p‖ * ‖q - p‖ := (D (x t) - D p).le_opNorm _
        _ ≤ k * ‖x t - p‖ * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (hD _ (hx ht) _ hp) (norm_nonneg _)
        _ = _ := by
          simp only [Pi.mul_apply, x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          ring
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

theorem ballIncrementBound {P : Type u} {Y : Type v}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {c : P} {R M : ℝ} {f : P → Y} {D : P → P →L[ℝ] Y}
    (hf : ∀ x ∈ Metric.ball c R, HasFDerivAt f (D x) x)
    (hD : ∀ x ∈ Metric.ball c R, ‖D x‖ ≤ M)
    {p q : P} (hp : p ∈ Metric.ball c R) (hq : q ∈ Metric.ball c R) :
    ‖f q - f p‖ ≤ M * ‖p - q‖ := by
  rw [norm_sub_rev p q]
  exact (convex_ball c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hf x hx).hasFDerivWithinAt) hD hp hq

end FourVolumeAnalysis.AN02
