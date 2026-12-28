import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmoothExtension
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology Convolution
namespace FourVolumeAnalysis.AN04

theorem compactExtension : Expected.compactExtension := by
  intro K hK f hf
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed (⟨f, hf⟩ : C(K, ℂ))
  obtain ⟨u, hu, _, hc, _⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty K)
  refine ⟨(⇑u • ⇑g), u.continuous.smul g.continuous, hc.smul_right, fun z => ?_⟩
  change u z • g z = f z
  rw [hu z.property, Pi.one_apply, one_smul]
  exact DFunLike.congr_fun hg z

theorem le_planeModulus {F : ℂ → ℂ} (hf : Continuous F) (hc : HasCompactSupport F)
    {t : ℝ} {z w : ℂ} (h : ‖z - w‖ ≤ t) : ‖F z - F w‖ ≤ planeModulus F t := by
  obtain ⟨C, hC⟩ := (hc.isCompact_range hf).exists_bound_of_continuousOn continuousOn_id
  refine le_csSup ⟨C + C, ?_⟩ ⟨z, w, h, rfl⟩
  rintro _ ⟨x, y, _, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hC _ ⟨x,rfl⟩) (hC _ ⟨y,rfl⟩))

theorem modulusLimit : Expected.modulusLimit := by
  intro F hf hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with t ht ht'
  have h0 : ‖(0 : ℂ) - 0‖ ≤ t := by simpa using (show 0 < t from ht).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_planeModulus hf hc h0))]
  refine lt_of_le_of_lt (csSup_le ⟨_, 0, 0, h0, rfl⟩ ?_) (half_lt_self hε)
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [← dist_eq_norm]
  exact (hd' (by rw [dist_eq_norm]; exact hxy.trans_lt ht')).le

theorem mollifierExists : Expected.mollifierExists := by
  let b : ContDiffBump (0 : ℂ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨Complex.ofRealCLM ∘ b.normed volume, ⟨Complex.ofRealCLM.contDiff.comp
    b.contDiff_normed, b.hasCompactSupport_normed.comp_left (map_zero _), ?_⟩, ?_, ?_⟩
  · change tsupport (fun x => (↑(b.normed volume x) : ℂ)) ⊆ _
    have he : Function.support (fun x => (↑(b.normed volume x) : ℂ)) =
        Function.support (b.normed volume) := by ext; simp [Function.mem_support]
    rw [tsupport, he, ← tsupport, b.tsupport_normed_eq]
    exact closedBall_subset_ball (by change (1:ℝ)/2 < 1; norm_num)
  · intro z
    change (‖(↑(b.normed volume z) : ℂ)‖ : ℂ) = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _)]
    rfl
  · change (∫ z, (↑(b.normed volume z) : ℂ)) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

private def barOp : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
    Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I)

private lemma barOp_eq (A : ℂ →L[ℝ] ℂ) :
    barOp A = (A 1 + Complex.I * A Complex.I) / 2 := by
  change (2 : ℂ)⁻¹ * _ = _
  rw [div_eq_inv_mul]
  rfl

local notation "L" => ContinuousLinearMap.mul ℝ ℂ

lemma dbar_convolution {F g : ℂ → ℂ} (hf : Continuous F)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    dbar (F ⋆[L] g) z = ∫ t, F t * dbar g (z - t) := by
  have hi := (hc.fderiv ℝ).convolutionExists_right ((L).precompR ℂ)
    (hf.locallyIntegrable (μ := volume)) (hg.continuous_fderiv (by simp)) z
  unfold ConvolutionExistsAt at hi
  rw [dbar, ← barOp_eq, (hc.hasFDerivAt_convolution_right L
    (hf.locallyIntegrable (μ := volume)) (hg.of_le (by simp)) z).fderiv,
    convolution_def, ← barOp.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [barOp_eq]
  change (F t * fderiv ℝ g (z-t) 1 + Complex.I * (F t * fderiv ℝ g (z-t) Complex.I)) / 2 = _
  unfold dbar
  ring

lemma integral_dbar_zero {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ t, dbar g t) = 0 := by
  have he : ((fun _ : ℂ => (1 : ℂ)) ⋆[L] g) = fun _ => ∫ t, g t := by
    funext z
    change (∫ t, 1 * g (z-t)) = _
    simp only [one_mul]
    exact integral_sub_left_eq_self g volume z
  have h := dbar_convolution (continuous_const (y := (1 : ℂ))) hg hc 0
  rw [he] at h
  simp only [one_mul] at h
  rw [integral_sub_left_eq_self (dbar g) volume 0] at h
  rw [← h, dbar, (hasFDerivAt_const (𝕜 := ℝ) (∫ t, g t) (0:ℂ)).fderiv]
  simp

lemma dbar_planeDilate {ρ : ℂ → ℂ} (h : PlaneMollifier ρ) (δ : ℝ) (z : ℂ) :
    dbar (planeDilate ρ δ) z = (δ ^ 2)⁻¹ • δ⁻¹ • dbar ρ (δ⁻¹ • z) := by
  have hd := (((h.1.1.differentiable (by simp) (δ⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).fun_const_smul δ⁻¹)).fun_const_smul (δ^2)⁻¹)
  change HasFDerivAt (planeDilate ρ δ) _ z at hd
  rw [dbar, hd.fderiv, dbar]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma centered_bound {F g : ℂ → ℂ} (hf : Continuous F) (hc : HasCompactSupport F)
    (hg : Continuous g) (hk : HasCompactSupport g) {δ : ℝ}
    (hs : tsupport g ⊆ closedBall 0 δ) (z : ℂ) :
    ‖(∫ t, F t * g (z - t)) - F z * (∫ t, g t)‖ ≤
      planeModulus F δ * ∫ t, ‖g t‖ := by
  have hi : Integrable (fun t => F t * g (z - t)) :=
    hk.convolutionExists_right L (hf.locallyIntegrable (μ := volume)) hg z
  have hj := (hg.integrable_of_hasCompactSupport (μ := volume) hk).comp_sub_left z
  rw [← integral_sub_left_eq_self g volume z, ← integral_const_mul,
    ← integral_sub hi (hj.const_mul (F z)),
    ← integral_sub_left_eq_self (fun t => ‖g t‖) volume z, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hj.norm.const_mul _) (Eventually.of_forall fun t => ?_)
  rw [← sub_mul, norm_mul]
  by_cases h : g (z-t) = 0
  · simp [h]
  have ht := hs (subset_tsupport g h)
  rw [mem_closedBall, dist_zero_right, norm_sub_rev] at ht
  exact mul_le_mul_of_nonneg_right (le_planeModulus hf hc ht) (norm_nonneg _)

lemma planeDilate_mass {ρ : ℂ → ℂ} (h : PlaneMollifier ρ) {δ : ℝ} (hd : 0 < δ) :
    (∫ z, planeDilate ρ δ z) = 1 ∧ (∫ z, ‖planeDilate ρ δ z‖) = 1 := by
  have hm : (∫ z, planeDilate ρ δ z) = 1 := by
    unfold planeDilate
    rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume ρ hd.le,
      Complex.finrank_real_complex, inv_smul_smul₀ (pow_ne_zero 2 hd.ne'), h.2.2]
  refine ⟨hm, Complex.ofReal_injective ?_⟩
  rw [← integral_complex_ofReal, Complex.ofReal_one, ← hm]
  apply integral_congr_ae
  filter_upwards with z
  rw [planeDilate, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.ofReal_mul, h.2.1]
  simp only [Complex.real_smul]

lemma planeDilate_dbar_norm {ρ : ℂ → ℂ} (h : PlaneMollifier ρ) {δ : ℝ} (hd : 0 < δ) :
    (∫ z, ‖dbar (planeDilate ρ δ) z‖) = (∫ z, ‖dbar ρ z‖) / δ := by
  simp only [dbar_planeDilate h, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd), abs_of_pos (inv_pos.mpr (pow_pos hd 2))]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun z => ‖dbar ρ z‖) hd.le,
    Complex.finrank_real_complex, smul_eq_mul]
  field_simp

lemma planeDilate_support {ρ : ℂ → ℂ} (h : PlaneMollifier ρ) {δ : ℝ} (hd : 0 < δ) :
    tsupport (planeDilate ρ δ) ⊆ closedBall 0 δ := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  have hne : ρ (δ⁻¹ • z) ≠ 0 := by
    intro he
    exact hz (by rw [planeDilate, he, smul_zero])
  have ht := h.1.2.2 (subset_tsupport ρ hne)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd), inv_mul_lt_iff₀ hd, mul_one] at ht
  rw [mem_closedBall, dist_zero_right]
  exact ht.le

theorem smoothBounds : Expected.smoothBounds := by
  intro ρ h F hf hc δ hd
  let g := planeDilate ρ δ
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const (c := (δ^2)⁻¹)).smul (h.1.1.comp ((contDiff_const (c := δ⁻¹)).smul contDiff_id))
  have hs : tsupport g ⊆ closedBall 0 δ := planeDilate_support h hd
  have hk : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport g).trans hs)
  refine ⟨hk.contDiff_convolution_right L (hf.locallyIntegrable (μ := volume)) hg,
    hc.convolution L hk, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨hm, hn⟩ := planeDilate_mass h hd
    have hb := centered_bound hf hc hg.continuous hk hs z
    unfold g at hb
    rw [hm, hn, mul_one, mul_one] at hb
    exact hb
  · have he : dbar g = barOp ∘ fderiv ℝ g :=
      funext fun x => (barOp_eq _).symm
    have hdc : Continuous (dbar g) := he.symm ▸
      barOp.continuous.comp (hg.continuous_fderiv (by simp))
    have hds : tsupport (dbar g) ⊆ closedBall 0 δ := by
      refine closure_minimal ?_ isClosed_closedBall
      intro x hx
      apply hs
      apply tsupport_fderiv_subset ℝ
      apply subset_tsupport
      intro hu
      exact hx (by rw [he, Function.comp_apply, hu, map_zero])
    have hdk := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) ((subset_tsupport (dbar g)).trans hds)
    have hb := centered_bound hf hc hdc hdk hds z
    rw [integral_dbar_zero hg hk, mul_zero, sub_zero] at hb
    change ‖dbar (F ⋆[L] g) z‖ ≤ _
    rw [dbar_convolution hf hg hk, mul_div_assoc]
    unfold g at hb
    rw [planeDilate_dbar_norm h hd] at hb
    exact hb

end FourVolumeAnalysis.AN04
