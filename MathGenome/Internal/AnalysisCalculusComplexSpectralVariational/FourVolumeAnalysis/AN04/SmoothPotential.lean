import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmoothPotential
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_09
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Metric Set Real Filter
open scoped ContDiff Convolution
open Complex (I)

noncomputable section
namespace FourVolumeAnalysis.AN04.SmoothPotential

private lemma kernelLocal : LocallyIntegrable cauchyKernel volume := by
  have e : cauchyKernel = -(fun w : ℂ => cauchyKernel (0-w)) := by
    funext w
    simp [cauchyKernel]
  rw [e]
  exact (AreaKernel.locallyIntegrable_cauchyKernel_sub 0).neg

private lemma conv (h : ℂ → ℂ) :
    cauchyPotential h = cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h := by
  rw [← convolution_flip]
  rfl

variable {h : ℂ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
include hd hc

theorem smooth : ContDiff ℝ ∞ (cauchyPotential h) := by
  rw [conv]
  exact hc.contDiff_convolution_right _ kernelLocal hd

theorem directional (z v : ℂ) :
    fderiv ℝ (cauchyPotential h) z v =
    cauchyPotential (fun x => fderiv ℝ h x v) z := by
  rw [conv, conv, (hc.hasFDerivAt_convolution_right _ kernelLocal (hd.of_le (by simp)) z).fderiv,
    convolution_precompR_apply _ kernelLocal (hc.fderiv ℝ) (hd.continuous_fderiv (by simp))]

private lemma dirInt (z v : ℂ) :
    Integrable (fun w => cauchyKernel (z-w) * fderiv ℝ h w v) volume :=
  (AreaKernel.locallyIntegrable_cauchyKernel_sub z).integrable_smul_right_of_hasCompactSupport
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)

theorem solves : dbar (cauchyPotential h) = h := by
  funext z
  unfold dbar
  rw [directional hd hc, directional hd hc]
  unfold cauchyPotential
  conv_rhs => rw [C01_09.cauchyGreen hd hc z]
  rw [← integral_const_mul, ← integral_add (dirInt hd hc z 1)
    ((dirInt hd hc z I).const_mul I), ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [dbar, cauchyKernel, div_eq_mul_inv, mul_inv]
  ring

private lemma dirZero (v : ℂ) : (∫ w, fderiv ℝ h w v) = 0 := by
  have hi := ((hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
    (μ := volume) (hc.fderiv_apply ℝ v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℂ)) (g := h) (v := v) (μ := volume)
    (by simp) (by simpa using hi) (by simpa using hd.continuous.integrable_of_hasCompactSupport hc (μ := volume))
    (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable (by simp) x)
  simpa using he

omit hd hc in
private lemma kernelBound {z w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hw : ‖w‖ ≤ R)
    (hz : 2*R < ‖z‖) :
    ‖cauchyKernel (z-w) - cauchyKernel z‖ ≤ 8*R / (1+‖z‖)^2 := by
  have a : 0 < ‖z‖ := by linarith
  have b : ‖z‖ - ‖w‖ ≤ ‖z-w‖ := norm_sub_norm_le z w
  have c : 0 < ‖z-w‖ := by linarith
  have e : cauchyKernel (z-w) - cauchyKernel z = w / ((π : ℂ) * (z-w) * z) := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have hz' := norm_pos_iff.mp a
    have hw' := norm_pos_iff.mp c
    unfold cauchyKernel
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ R * ((4*‖z-w‖) * (2*‖z‖)) := by
      rw [sq]
      gcongr <;> linarith
    _ = 8*R * (1 * ‖z-w‖ * ‖z‖) := by ring
    _ ≤ _ := by
      have : 0 ≤ R := by linarith
      gcongr
      linarith [pi_gt_three]

theorem directionalL2 (v : ℂ) :
    MemLp (fun z => fderiv ℝ (cauchyPotential h) z v) 2 volume := by
  let g := fun w => fderiv ℝ h w v
  have hg : Continuous g := (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport g := hc.fderiv_apply ℝ v
  have hi := hg.integrable_of_hasCompactSupport (μ := volume) hs
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  let A := 8*R * ∫ w, ‖g w‖
  have bound (z : ℂ) (hz : 2*R < ‖z‖) :
      ‖fderiv ℝ (cauchyPotential h) z v‖ ≤ A / (1+‖z‖)^2 := by
    rw [directional hd hc]
    change ‖∫ w, cauchyKernel (z-w) * g w‖ ≤ _
    have hz0 : (∫ w, cauchyKernel z * g w) = 0 := by
      rw [integral_const_mul, show (∫ w, g w) = 0 from dirZero hd hc v, mul_zero]
    rw [← sub_zero (∫ w, cauchyKernel (z-w) * g w), ← hz0,
      ← integral_sub (dirInt hd hc z v) (hi.const_mul _)]
    refine le_trans (norm_integral_le_of_norm_le
      (hi.norm.const_mul (8*R / (1+‖z‖)^2)) ?_) ?_
    · filter_upwards with w
      change ‖cauchyKernel (z-w) * g w - cauchyKernel z * g w‖ ≤ _
      rw [← sub_mul, norm_mul]
      by_cases hw : g w = 0
      · simp [hw]
      have hw' := hr (subset_tsupport g (show w ∈ Function.support g from hw))
      rw [mem_closedBall, dist_zero_right] at hw'
      exact mul_le_mul_of_nonneg_right (kernelBound hR (hw'.trans (le_max_right _ _)) hz)
        (norm_nonneg _)
    · rw [integral_const_mul]
      unfold A
      exact le_of_eq (by ring)
  have hf : Continuous (fun z => fderiv ℝ (cauchyPotential h) z v) :=
    ((smooth hd hc).continuous_fderiv (by simp)).clm_apply continuous_const
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  have hsq := hf.norm.pow 2
  let S := closedBall (0 : ℂ) (2*R)
  have hl := hsq.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (2*R))
  have ht : Integrable (fun z : ℂ => (1+‖z‖)^(-(4:ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
  rw [← integrableOn_univ, ← union_compl_self S]
  refine hl.union ((ht.const_mul (A^2)).integrableOn.mono' hsq.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0 : ℂ)) (ε := 2*R)).compl] with z hz
  simp only [S, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity)]
  norm_num
  convert pow_le_pow_left₀ (norm_nonneg _) (bound z hz) 2 using 1
  rw [div_pow, ← pow_mul, div_eq_mul_inv]

omit hd hc in
theorem smoothPotential (h : ℂ → ℂ) (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ContDiff ℝ ∞ (cauchyPotential h) ∧
    dbar (cauchyPotential h) = h ∧
    LocallyL2On Set.univ (cauchyPotential h) ∧
    MemLp (wirtinger (cauchyPotential h)) 2 volume := by
  have hv := smooth hd hc
  refine ⟨hv, solves hd hc, ?_, ?_⟩
  · intro C hC _
    rw [memLp_two_iff_integrable_sq_norm hv.continuous.aestronglyMeasurable]
    exact (hv.continuous.norm.pow 2).continuousOn.integrableOn_compact hC
  · unfold wirtinger
    simp only [div_eq_mul_inv]
    exact ((directionalL2 hd hc 1).sub ((directionalL2 hd hc I).const_mul I)).mul_const _

end FourVolumeAnalysis.AN04.SmoothPotential
