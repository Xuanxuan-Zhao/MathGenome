import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.AreaKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Metric Set Real
open scoped ContDiff Topology

namespace FourVolumeAnalysis.AN04.AreaKernel

theorem integral_inv_norm_sub_ball (z : ℂ) (R : ℝ) (hR : 0 < R) :
    (∫ w in ball z R, ‖w - z‖⁻¹ ∂volume) = 2 * π * R := by
  let S := Ioo (0 : ℝ) R ×ˢ Ioo (-π) π
  have hm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← integral_indicator measurableSet_ball, ← integral_add_right_eq_self _ z,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, S.indicator (fun _ => (1 : ℝ)) p := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      intro p hp
      have hr : 0 < p.1 := hp.1
      have ha : p.2 ∈ Ioo (-π) π := hp.2
      simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_right,
        Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul, S, mem_prod, mem_Ioo,
        hr, true_and, show -π < p.2 ∧ p.2 < π from ha, and_true]
      split <;> simp [hr.ne']
    _ = ∫ _p in S, (1 : ℝ) := by
      have hs : S ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := fun _ h => ⟨h.1.1, h.2⟩
      rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hs]
    _ = _ := by
      unfold S
      rw [setIntegral_const, Measure.volume_eq_prod, measureReal_prod_prod,
        volume_real_Ioo_of_le hR.le, volume_real_Ioo_of_le (by linarith [pi_pos]),
        smul_eq_mul, mul_one, sub_zero, sub_neg_eq_add, ← two_mul, mul_comm]

theorem integrableOn_inv_norm_sub_ball (z : ℂ) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun w : ℂ => ‖w - z‖⁻¹) (ball z R) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_inv_norm_sub_ball z R hR]
  positivity

theorem locallyIntegrable_inv_norm_sub (z : ℂ) :
    LocallyIntegrable (fun w : ℂ => ‖w - z‖⁻¹) volume := by
  intro x
  exact ⟨ball z (dist x z + 1), isOpen_ball.mem_nhds (mem_ball.mpr (by linarith)),
    integrableOn_inv_norm_sub_ball z _ (by positivity)⟩

theorem locallyIntegrable_cauchyKernel_sub (z : ℂ) :
    LocallyIntegrable (fun w => cauchyKernel (z - w)) volume := by
  intro x
  obtain ⟨s, hs, hi⟩ := locallyIntegrable_inv_norm_sub z x
  refine ⟨s, hs, ?_⟩
  unfold IntegrableOn cauchyKernel
  apply (integrable_norm_iff (by apply Measurable.aestronglyMeasurable; fun_prop)).mp
  simp only [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos, norm_sub_rev z, one_div, mul_inv]
  exact hi.const_mul π⁻¹

theorem integrable_cauchyKernel_mul_dbar (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (z : ℂ) :
    Integrable (fun w => cauchyKernel (z - w) * dbar φ w) volume := by
  have hd := hφ.continuous_fderiv (by simp)
  have hcont : Continuous (dbar φ) := by
    unfold dbar
    exact ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const))).div_const _
  have hs : HasCompactSupport (dbar φ) := by
    have hI := (hc.fderiv_apply ℝ Complex.I).comp_left
      (g := fun a : ℂ => Complex.I * a) (mul_zero _)
    exact ((hc.fderiv_apply ℝ 1).add hI).comp_left (g := fun a : ℂ => a / 2) (zero_div _)
  exact (locallyIntegrable_cauchyKernel_sub z).integrable_smul_right_of_hasCompactSupport
    hcont hs

end FourVolumeAnalysis.AN04.AreaKernel
