import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PointRecovery
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Set P102.U2
open scoped Topology ENNReal
namespace JointExpansions.AN16

private lemma conditions {K : ℝ → ℝ → ℝ} (hk : KernelProperties K) :
    ApproximateIdentitiesExpected.Conditions volume (fun ε v => (K ε v : ℂ)) := by
  have normK (ε : ℝ) (hε : 0 < ε) (v : ℝ) : ‖(K ε v : ℂ)‖ = K ε v := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hk.1 ε hε).1 v)]
  refine ⟨fun ε hε => (hk.1 ε hε).2.1.ofReal, ?_, ⟨1, zero_le_one, ?_⟩, ?_⟩
  · intro ε hε
    rw [integral_complex_ofReal, (hk.1 ε hε).2.2.1, Complex.ofReal_one]
  · intro ε hε
    simp only [normK ε hε, (hk.1 ε hε).2.2.1, le_refl]
  · intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hk.2 δ hδ).1 (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [normK ε hε, dist_zero_right, Real.norm_eq_abs]
    exact setIntegral_mono_set (hk.1 ε hε).2.1.integrableOn
      (ae_of_all _ (hk.1 ε hε).1) (ae_of_all _ fun v h => (show δ < |v| from h).le)

private lemma recovery {K m : ℝ → ℝ → ℝ} {J : Expected.dampedInverseType}
    (hk : KernelProperties K) (hj : DampedFormula m K J)
    (g : ℝ → ℂ) (hg : Integrable g) :
    RecoversL1 (J g hg) g ∧ TendstoInMeasure volume (J g hg) (𝓝[>] 0) g := by
  let k := fun ε v => (K ε v : ℂ)
  obtain ⟨hi, ht⟩ := ApproximateIdentities.lp_recovery volume k (conditions hk)
    1 le_rfl ENNReal.one_ne_top g (memLp_one_iff_integrable.mpr hg)
  have eq (ε : ℝ) (hε : 0 < ε) :
      J g hg ε = fun x => ∫ y, k ε (x-y) * g y := by
    funext x
    rw [ApproximateIdentities.convolution_swap, (hj g hg ε hε x).2.2]
  have hi' (ε : ℝ) (hε : 0 < ε) : Integrable (J g hg ε) := by
    rw [eq ε hε]
    exact memLp_one_iff_integrable.mp (hi ε hε).2
  have ht' : Tendsto (fun ε => eLpNorm (J g hg ε - g) 1 volume) (𝓝[>] 0) (𝓝 0) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [eq ε hε]
    rfl
  refine ⟨⟨hi', ?_⟩, tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht'⟩
  have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht'
  rw [ENNReal.toReal_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hm := ((hi' ε hε).sub hg).aestronglyMeasurable
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm hm]
  exact (integral_norm_eq_lintegral_enorm hm).symm

private lemma removeAbel (g : ℝ → ℂ) (hg : Integrable g)
    (hf : Integrable (lineFourier g)) (u : ℝ) :
    Tendsto (fun ε => abelInverse g hg ε u) (𝓝[>] 0)
      (𝓝 (lineInverse (lineFourier g) u)) := by
  unfold abelInverse lineInverse
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖lineFourier g ξ‖)
    ?_ ?_ hf.norm (ae_of_all _ fun ξ => ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (DampedKernels.abelDamping.2 g hg ε hε u).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun ξ => ?_
    have he : 0 < ε := hε
    rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le)
        (abs_nonneg _)))
  · have ht : Tendsto (fun ε : ℝ => (Real.exp (-ε * |ξ|) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => (Real.exp (-ε * |ξ|) : ℂ)) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    simpa only [mul_one] using
      (ht.const_mul (Complex.exp (Complex.I * ↑(u * ξ)))).mul_const (lineFourier g ξ)

theorem fourierRecovery : Expected.fourierRecovery := by
  intro g hg
  obtain ⟨ha, hm⟩ := recovery DampedKernels.abelDamping.1 DampedKernels.abelDamping.2 g hg
  have hp := PointRecovery.pointRecovery g hg
  have inv (hf : Integrable (lineFourier g)) : lineInverse (lineFourier g) =ᵐ[volume] g := by
    obtain ⟨s, hs, hlim⟩ := hm.exists_seq_tendsto_ae'
    filter_upwards [hlim] with u hu
    exact tendsto_nhds_unique ((removeAbel g hg hf u).comp hs) hu
  refine ⟨ha, (recovery DampedKernels.gaussianDamping.1
    DampedKernels.gaussianDamping.2 g hg).1, hp,
    fun hf => ⟨inv hf, fun u l hl =>
      tendsto_nhds_unique (removeAbel g hg hf u) (hp u l hl).1⟩, ?_⟩
  intro hz
  refine (inv ((integrable_zero _ _ _).congr hz.symm)).symm.trans ?_
  refine ae_of_all _ fun u => ?_
  unfold lineInverse
  have eq : (∫ ξ : ℝ, Complex.exp (Complex.I * ↑(u * ξ)) * lineFourier g ξ) =
      ∫ _ : ℝ, (0 : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hz] with ξ hξ
    simp [hξ]
  rw [eq]
  simp

end JointExpansions.AN16
