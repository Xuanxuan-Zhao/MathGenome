import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.AreaKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
open Complex (I)

noncomputable section
namespace FourVolumeAnalysis.AN04.C01_09

private def u (t : ℝ) : ℂ := cos t + sin t * I

private lemma unit_norm (t : ℝ) : ‖u t‖ = 1 := by
  simp [u]

private lemma du (t : ℝ) : HasDerivAt u (I * u t) t := by
  have h := (Real.hasDerivAt_cos t).ofReal_comp.add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const I)
  convert h using 1
  · rfl
  unfold u
  rw [Complex.ofReal_neg]
  linear_combination (sin t : ℂ) * Complex.I_sq

-- Express twice the Wirtinger derivative in the rotated orthonormal frame.
private lemma rotate (D : ℂ →L[ℝ] ℂ) (t : ℝ) :
    (D (u t) + I * D (I * u t)) * u t = D 1 + I * D I := by
  have h₁ : u t = cos t • (1 : ℂ) + sin t • I := by simp [Complex.real_smul, u]
  have h₂ : I * u t = cos t • I - sin t • (1 : ℂ) := by
    simp only [Complex.real_smul, u]
    linear_combination (sin t : ℂ) * Complex.I_sq
  rw [h₂, h₁, map_sub, map_add]
  simp only [map_smul]
  simp only [Complex.real_smul]
  have h : (sin t : ℂ)^2 + (cos t : ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq t
  linear_combination (D 1 + I * D I) * h +
    ((cos t : ℂ) * sin t * D I - (sin t : ℂ)^2 * D 1) * Complex.I_sq

private def w (z : ℂ) (r t : ℝ) := (r : ℂ) * u t + z
private def radial (φ : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  fderiv ℝ φ (w z r t) (u t)
private def angular (φ : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  fderiv ℝ φ (w z r t) (I * u t)

variable {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : ℂ)
include hφ

private lemma angular_zero (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioo (-π) π, angular φ z r t) = 0 := by
  have hd : ∀ t, HasDerivAt (fun s => φ (w z r s)) ((r : ℂ) * angular φ z r t) t := by
    intro t
    have g : HasDerivAt (w z r) (r • (I * u t)) t := by
      rw [Complex.real_smul]
      exact ((du t).const_mul (r : ℂ)).add_const z
    rw [← Complex.real_smul]
    simpa only [Function.comp_def, map_smul, angular] using
      ((hφ.differentiable (by simp) (w z r t)).hasFDerivAt.comp_hasDerivAt t g)
  have hc : Continuous (fun t => (r : ℂ) * angular φ z r t) := by
    have hf := hφ.continuous_fderiv (by simp)
    unfold angular w u
    fun_prop
  have he : w z r π = w z r (-π) := by simp [w,u]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable (-π) π)
  rw [he, sub_self, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_const_mul] at hh
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hr.ne')


omit hφ in
private lemma outside {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall z R)
    {r : ℝ} (hr : R < r) (t : ℝ) : w z r t ∉ tsupport φ := by
  intro h
  have hb := Metric.mem_closedBall.mp (hR h)
  simp [dist_eq_norm, w, unit_norm] at hb
  exact hr.not_ge ((le_abs_self r).trans hb)

-- Compact support confines the derivatives to a bounded rectangle in polar coordinates.
private lemma polar_int {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall z R)
    (v : ℝ → ℂ) (hv : Continuous v) :
    IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ φ (w z p.1 p.2) (v p.2))
      (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ (w z p.1 p.2) (v p.2)) := by
    have hf := hφ.continuous_fderiv (by simp)
    unfold w u
    fun_prop
  refine (hc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := -π) (b := π)))).of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  intro p hp
  have hr : R < p.1 := lt_of_not_ge fun h =>
    hp.2 ⟨⟨le_of_lt hp.1.1, h⟩, Ioo_subset_Icc_self hp.1.2⟩
  rw [fderiv_of_notMem_tsupport ℝ (outside z hR hr p.2)]
  rfl

private lemma radial_int {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall z R) (t : ℝ) :
    (∫ r in Ioi (0 : ℝ), radial φ z r t) = -φ z := by
  have hd : ∀ r : ℝ, HasDerivAt (fun s => φ (w z s t)) (radial φ z r t) r := by
    intro r
    have g : HasDerivAt (fun s => w z s t) (u t) r := by
      simpa [w] using (((hasDerivAt_id' r).ofReal_comp.mul_const (u t)).add_const z)
    exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r g
  have hc : Continuous (fun r => radial φ z r t) := by
    have hf := hφ.continuous_fderiv (by simp)
    unfold radial w
    fun_prop
  have hi : IntegrableOn (fun r => radial φ z r t) (Ioi 0) := by
    refine (hc.integrableOn_Icc (a := 0) (b := R)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro r hr
    have h : R < r := lt_of_not_ge fun h => hr.2 ⟨le_of_lt hr.1,h⟩
    unfold radial
    rw [fderiv_of_notMem_tsupport ℝ (outside z hR h t)]
    rfl
  have ht : Tendsto (fun r => φ (w z r t)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (image_eq_zero_of_notMem_tsupport (outside z hR hr t)).symm
  simpa [w] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hi ht

omit hφ in
private lemma polar_value (r t : ℝ) (hr : 0 < r) :
    r • (dbar φ (w z r t) / (z - w z r t)) =
      (-1 / 2 : ℂ) * (radial φ z r t + I * angular φ z r t) := by
  have hu : u t ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : z - w z r t = -((r : ℂ) * u t) := by unfold w; ring
  rw [hw, Complex.real_smul]
  unfold dbar radial angular
  rw [← rotate (fderiv ℝ φ (w z r t)) t]
  field_simp

theorem cauchyGreen (hc : HasCompactSupport φ) (z : ℂ) :
    φ z = (1 / (π : ℂ)) * ∫ a : ℂ, dbar φ a / (z - a) ∂volume := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall z
  let S := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  let F := fun p : ℝ × ℝ => radial φ z p.1 p.2
  let G := fun p : ℝ × ℝ => angular φ z p.1 p.2
  have hF : IntegrableOn F S (volume.prod volume) :=
    polar_int hφ z hR u (by unfold u; fun_prop)
  have hG : IntegrableOn G S (volume.prod volume) :=
    polar_int hφ z hR (fun t => I * u t) (by unfold u; fun_prop)
  have a : (∫ p in S, G p ∂volume.prod volume) = 0 := by
    rw [setIntegral_prod _ hG]
    trans ∫ _ in Ioi (0 : ℝ), (0 : ℂ)
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => angular_zero hφ z r hr
    simp
  have b : (∫ p in S, F p ∂volume.prod volume) = ((π : ℂ) + π) * -φ z := by
    unfold IntegrableOn S at hF
    unfold S
    rw [← Measure.prod_restrict] at hF ⊢
    rw [integral_prod_symm F hF]
    change (∫ t in Ioo (-π) π, ∫ r in Ioi (0 : ℝ), radial φ z r t) = _
    simp_rw [radial_int hφ z hR]
    rw [setIntegral_const, volume_real_Ioo_of_le (by linarith [pi_pos]), Complex.real_smul,
      sub_neg_eq_add, Complex.ofReal_add]
  have h : (∫ a : ℂ, dbar φ a / (z - a)) =
      ∫ p in S, (-1 / 2 : ℂ) * (F p + I * G p) ∂volume.prod volume := by
    rw [← integral_add_right_eq_self _ z, ← Complex.integral_comp_polarCoord_symm,
      polarCoord_target, Measure.volume_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    simp only [Complex.polarCoord_symm_apply]
    exact polar_value z p.1 p.2 hp.1
  rw [h, integral_const_mul, integral_add hF (hG.const_mul I), integral_const_mul, a, b]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

omit hφ in
theorem dbar_cauchyKernel :
    EqOnPlaneTests univ (testDerivative dbar (planePairing univ cauchyKernel))
      (fun φ => φ 0) := by
  refine ⟨isOpen_univ, ?_⟩
  intro ψ hψ
  unfold testDerivative planePairing
  rw [setIntegral_univ]
  change _ = ψ 0
  rw [cauchyGreen hψ.1 hψ.2.1 0, ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cauchyKernel, zero_sub, div_eq_mul_inv, mul_inv]
  ring

end FourVolumeAnalysis.AN04.C01_09
