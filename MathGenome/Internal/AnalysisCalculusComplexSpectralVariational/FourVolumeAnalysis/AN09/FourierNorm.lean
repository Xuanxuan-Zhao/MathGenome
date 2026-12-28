import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open MeasureTheory FourierTransform Filter Topology SchwartzMap
open scoped Real RealInnerProductSpace ContDiff

namespace FourVolumeAnalysis.AN09

private theorem agreement (g : ℝ → ℂ) (hg : Integrable g) (h : MemLp g 2) :
    𝓕 g =ᵐ[volume] (⇑(𝓕 (h.toLp g) : Lp ℂ 2 (volume : Measure ℝ))) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hφ hK
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hK.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hs.toSchwartzMap hd
  have swap : (∫ x, 𝓕 ψ x • g x) = ∫ x, ψ x • 𝓕 g x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner ψ.integrable hg
  calc
    _ = ∫ x, ψ x • 𝓕 g x := by simp [ψ]
    _ = ∫ x, 𝓕 ψ x • g x := swap.symm
    _ = Lp.toTemperedDistribution (h.toLp g) (𝓕 ψ) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    _ = Lp.toTemperedDistribution (𝓕 (h.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ψ := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = _ := by simp [ψ]

private theorem phase (g : ℝ → ℂ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * π * Complex.I * ξ * x) * g x) = 𝓕 g ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  push_cast
  ring_nf

theorem fourier_ae_eq_L2 (g : ℝ → ℂ) (hg : Integrable g) (h : MemLp g 2) :
    (fun ξ : ℝ => ∫ x : ℝ, Complex.exp (-2 * π * Complex.I * ξ * x) * g x)
      =ᵐ[volume] (⇑(𝓕 (h.toLp g) : Lp ℂ 2 (volume : Measure ℝ))) := by
  simp_rw [phase]
  exact agreement g hg h

private theorem rescale (g : ℝ → ℂ) :
    (fun t : ℝ => ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * g x) =
    fun t : ℝ => 𝓕 g (t / (2 * π)) := by
  funext t
  rw [← phase]
  congr 1
  funext x
  congr 2
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem sq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow] using (L2.inner_def (𝕜 := ℂ) f f).symm

theorem spectral_plancherel (g : ℝ → ℂ) (hg : Integrable g) (h : MemLp g 2) :
    let F := fun t : ℝ => ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * g x
    Integrable (fun t => ‖F t‖ ^ 2) ∧
      (∫ t, ‖F t‖ ^ 2) = 2 * π * ∫ x, ‖g x‖ ^ 2 := by
  rw [rescale]
  have hp : 0 < 2 * π := by positivity
  have hm := (Lp.memLp _).ae_eq (agreement g hg h).symm
  constructor
  · exact hm.norm.integrable_sq.comp_div hp.ne'
  · have hs := Measure.integral_comp_div (fun x => ‖𝓕 g x‖ ^ 2) (2 * π)
    rw [abs_of_pos hp, smul_eq_mul] at hs
    refine hs.trans (congrArg (fun r => 2 * π * r) ?_)
    calc
      _ = ∫ x, ‖(𝓕 (h.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [agreement g hg h] with x hx
        rw [hx]
      _ = ‖h.toLp g‖ ^ 2 := by rw [sq_integral, Lp.norm_fourier_eq]
      _ = _ := by
        rw [← sq_integral]
        apply integral_congr_ae
        filter_upwards [h.coeFn_toLp] with x hx
        rw [hx]

theorem spectral_decay (g : ℝ → ℂ) (_hg : Integrable g) :
    let F := fun t : ℝ => ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * g x
    Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
  rw [rescale]
  have hp : 0 < 2 * π := by positivity
  have hd := Real.zero_at_infty_fourier g
  exact ⟨(hd.mono_left atTop_le_cocompact).comp (tendsto_id.atTop_div_const hp),
    (hd.mono_left atBot_le_cocompact).comp (tendsto_id.atBot_div_const hp)⟩

end FourVolumeAnalysis.AN09
