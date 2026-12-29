import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Real
noncomputable section
namespace JointExpansions.AN16
def Transforms.halfLine := JointExpansions.AN16.halfLine
def Transforms.logMeasure := JointExpansions.AN16.logMeasure
def Transforms.laplaceWeight := JointExpansions.AN16.laplaceWeight
def Transforms.mellinWeight := JointExpansions.AN16.mellinWeight
def Transforms.laplaceNorm := JointExpansions.AN16.laplaceNorm
def Transforms.mellinNorm := JointExpansions.AN16.mellinNorm
def Transforms.LaplaceMem := JointExpansions.AN16.LaplaceMem
def Transforms.MellinMem := JointExpansions.AN16.MellinMem
def Transforms.LaplaceSpace := JointExpansions.AN16.LaplaceSpace
def Transforms.MellinSpace := JointExpansions.AN16.MellinSpace
def Transforms.laplace := JointExpansions.AN16.laplace
def Transforms.mellinKernel := JointExpansions.AN16.mellinKernel
def Transforms.mellinTransform := JointExpansions.AN16.mellinTransform
def Transforms.fourier := JointExpansions.AN16.fourier
def Transforms.inverseFourier := JointExpansions.AN16.inverseFourier

theorem powerConvention : Expected.powerConvention := by
  intro x hx s
  have h : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero h, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  constructor <;> rw [mul_comm]

theorem mellinBridge : Expected.mellinBridge := by
  intro f s
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := by fun_prop
  have ht : ∀ᵐ x ∂halfLine, ENNReal.ofReal x⁻¹ < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal x⁻¹).toReal • mellinKernel f s x) =ᵐ[halfLine]
      (fun x : ℝ => (x : ℂ) ^ (s - 1) • f x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    change 0 < x at hx
    have h : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le), Complex.real_smul, Complex.ofReal_inv,
      Complex.cpow_sub _ _ h, Complex.cpow_one, (powerConvention x hx s).1, smul_eq_mul, mellinKernel,
      div_eq_mul_inv]
    ring
  unfold mellinTransform logMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm ht,
      integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable ht]
  exact ⟨integral_congr_ae he, integrable_congr he⟩

theorem absoluteLaplace : Expected.absoluteLaplace := by
  intro f s hf
  obtain ⟨_, _, hm, hn⟩ := hf
  have hw : AEStronglyMeasurable (laplaceWeight s.re f) halfLine :=
    (show Measurable (fun t : ℝ => Real.exp (-s.re*t)) by fun_prop).aestronglyMeasurable.smul hm
  have hk := (show Measurable (fun t : ℝ => Complex.exp (-s*t)) by fun_prop).aestronglyMeasurable.mul hm
  apply memLp_one_iff_integrable.mp
  refine (eLpNorm_congr_norm_ae hk hw ?_).trans_lt hn
  filter_upwards with t
  simp [laplaceWeight, Complex.norm_exp]

theorem absoluteMellin : Expected.absoluteMellin := by
  intro f s hf
  obtain ⟨_, _, hm, hn⟩ := hf
  have hw : AEStronglyMeasurable (mellinWeight s.re f) logMeasure :=
    (show Measurable (fun x : ℝ => Real.exp (s.re * Real.log x)) by fun_prop).aestronglyMeasurable.smul hm
  have hk : AEStronglyMeasurable (mellinKernel f s) logMeasure :=
    (show Measurable (fun x : ℝ => Complex.exp (s * Real.log x)) by fun_prop).aestronglyMeasurable.mul hm
  apply (mellinBridge f s).2.mp
  apply memLp_one_iff_integrable.mp
  refine (eLpNorm_congr_norm_ae hk hw ?_).trans_lt hn
  filter_upwards with x
  simp [mellinKernel, mellinWeight, Complex.norm_exp]

theorem zeroExtension : Expected.zeroExtension := by
  intro c p f
  exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet

theorem fourierScale : Expected.fourierScale := by
  intro g ξ
  rw [fourier, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul]
  congr 2
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem laplaceCongr : Expected.laplaceCongr := by
  intro f g h c p s
  have hn : laplaceNorm c p f = laplaceNorm c p g := by
    apply eLpNorm_congr_ae
    filter_upwards [h] with x hx
    simp [laplaceWeight, hx]
  refine ⟨hn, ?_, ?_⟩
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [hx]
  · unfold LaplaceMem
    rw [hn, aestronglyMeasurable_congr h]

theorem mellinCongr : Expected.mellinCongr := by
  intro f g h c p s
  have hn : mellinNorm c p f = mellinNorm c p g := by
    apply eLpNorm_congr_ae
    filter_upwards [h] with x hx
    simp [mellinWeight, hx]
  refine ⟨hn, ?_, ?_⟩
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [mellinKernel, hx]
  · unfold MellinMem
    rw [hn, aestronglyMeasurable_congr h]

theorem map_exp_volume : Measure.map Real.exp volume = logMeasure := by
  ext s hs
  rw [Measure.map_apply Real.measurable_exp hs, logMeasure, withDensity_apply _ hs,
    ← lintegral_indicator hs, halfLine, ← Real.range_exp, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := Real.exp) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ, ← lintegral_indicator_one (Real.measurable_exp hs)]
  apply lintegral_congr
  intro u
  by_cases h : Real.exp u ∈ s
  · simp only [indicator_of_mem (show u ∈ Real.exp ⁻¹' s from h), indicator_of_mem h,
      abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
      mul_inv_cancel₀ (Real.exp_pos u).ne', ENNReal.ofReal_one, Pi.one_apply]
  · simp [indicator_of_notMem, h]

theorem logSubstitution : Expected.logSubstitution := by
  intro c p f
  rw [mellinNorm, ← map_exp_volume,
    (Real.measurable_exp.measurableEmbedding Real.exp_injective).eLpNorm_map_measure]
  simp [Function.comp_def, mellinWeight]

theorem plancherelScale : Expected.plancherelScale := by
  intro g
  have hp : 0 < 2 * π := by positivity
  have he : MeasurableEmbedding (fun x : ℝ => x * (2*π)⁻¹) :=
    (show Measurable (fun x : ℝ => x * (2*π)⁻¹) by fun_prop).measurableEmbedding
      (fun _ _ h => mul_right_cancel₀ (inv_ne_zero hp.ne') h)
  simp only [div_eq_mul_inv]
  have hmap := he.eLpNorm_map_measure (g := (fun x : ℝ => (𝓕 g) x : ℝ → ℂ)) (μ := volume) (p := 2)
  simp only [Function.comp_def] at hmap
  rw [← hmap, Real.map_volume_mul_right (inv_ne_zero hp.ne'),
    inv_inv, abs_of_pos hp, eLpNorm_smul_measure_of_ne_top (by simp) _ _ (Lp.aestronglyMeasurable _),
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le,
    ← Lp.norm_def, Lp.norm_fourier_eq, Real.sqrt_eq_rpow]
  simp
end JointExpansions.AN16
