import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MellinInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open MeasureTheory Set Filter Topology Asymptotics
open scoped Real ENNReal
namespace JointExpansions.AN16

private lemma power_bound {f : ℝ → ℂ} {C a : ℝ} {l : Filter ℝ}
    (hp : ∀ᶠ x in l, 0 < x) (h : ∀ᶠ x in l, ‖f x‖ ≤ C * x ^ (-a)) :
    f =O[l] (fun x => x ^ (-a)) := by
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hp, h] with x hx hfx
  rwa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]

private lemma exponent_of_convergence {f : ℝ → ℂ} {c : ℝ}
    (hl : LocallyIntegrableOn f (Ioi 0)) (hc : MellinConvergent f c) :
    c ∈ mellinExponents f := by
  have hm : AEStronglyMeasurable f logMeasure :=
    hl.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hi := (mellinBridge f c).2.mpr hc
  have he : mellinWeight c f = mellinKernel f c := by
    funext x
    simp [mellinWeight, mellinKernel, Complex.real_smul, Complex.ofReal_exp]
  refine ⟨le_rfl, ENNReal.one_lt_top, hm, ?_⟩
  rw [mellinNorm, he]
  exact memLp_one_iff_integrable.mpr hi

theorem mellinStrip : Expected.mellinStrip := by
  refine ⟨mellinInterior, ?_, ?_⟩
  · intro f c hc
    change MellinMem c 1 f at hc
    let m := fun u : ℝ => Real.exp (c*u) • f (Real.exp u)
    have hn : eLpNorm m 1 volume = mellinNorm c 1 f := logSubstitution c 1 f
    have hf := hc.2.2.1
    rw [← map_exp_volume] at hf
    have hm : AEStronglyMeasurable m volume :=
      (show Measurable (fun u : ℝ => Real.exp (c*u)) by fun_prop).aestronglyMeasurable.smul
        (hf.comp_measurable Real.measurable_exp)
    have hi : Integrable m := memLp_one_iff_integrable.mp (hn.trans_lt hc.2.2.2)
    refine ⟨hi, hn, ?_, ?_⟩
    · intro τ
      refine ⟨mellinFourierLine c τ f hc, ?_⟩
      rw [mellinFourierLine c τ f hc, ← hn, eLpNorm_one_eq_lintegral_enorm hm,
        ← integral_norm_eq_lintegral_enorm hm, fourier]
      apply (norm_integral_le_integral_norm _).trans
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards with u
      simp [m, Complex.norm_exp]
    · have he := fun τ : ℝ => (mellinFourierLine c τ f hc).trans (fourierScale m (-τ))
      rw [funext he]
      have ht : Tendsto (fun τ : ℝ => -τ / (2*π)) (cocompact ℝ) (cocompact ℝ) := by
        simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
          (tendsto_cocompact_mul_right₀ (show -(2*π)⁻¹ ≠ (0 : ℝ) by exact neg_ne_zero.mpr (by positivity)))
      exact (Real.zero_at_infty_fourier m).comp ht
  · intro f α β C _ hzero hinfty hlocal c hc
    have hl : LocallyIntegrableOn f (Ioi 0) := by
      intro x hx
      change 0 < x at hx
      exact ⟨Icc (x/2) (x+1), mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith)), hlocal _ _ (by linarith) (by linarith)⟩
    exact exponent_of_convergence hl (mellinConvergent_of_isBigO_rpow hl
      (power_bound (eventually_gt_atTop 0) hinfty) hc.2
      (power_bound self_mem_nhdsWithin hzero) hc.1)

end JointExpansions.AN16
