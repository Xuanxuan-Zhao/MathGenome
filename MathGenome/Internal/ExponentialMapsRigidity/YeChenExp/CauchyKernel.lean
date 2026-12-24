import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CauchyKernel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.GreenIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace YeChenExp

abbrev cauchyKernel := Specs.YeChenExp.CauchyKernel.cauchyKernel
abbrev cauchyPotential := Specs.YeChenExp.CauchyKernel.cauchyPotential

open Specs.YeChenExp.CauchyKernel

private theorem measurable_cauchyKernel : Measurable cauchyKernel := by
  change Measurable (fun z : ℂ => 1 / ((Real.pi : ℂ) * z))
  fun_prop

private theorem norm_cauchyKernel (z : ℂ) :
    ‖cauchyKernel z‖ = (Real.pi * ‖z‖)⁻¹ := by
  simp [cauchyKernel, Specs.YeChenExp.CauchyKernel.cauchyKernel, one_div,
    abs_of_pos Real.pi_pos]

private theorem integrableOn_cauchyKernel_ball (R : ℝ) :
    IntegrableOn cauchyKernel (closedBall 0 R) planeArea := by
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine ⟨(measurable_cauchyKernel.indicator measurableSet_closedBall).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻ z : ℂ, ‖(closedBall (0 : ℂ) R).indicator cauchyKernel z‖ₑ) < (∞ : ℝ≥0∞)
  rw [← Complex.lintegral_comp_polarCoord_symm]
  let s : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-Real.pi) Real.pi
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  let c := ENNReal.ofReal Real.pi⁻¹
  calc
    _ ≤ (∫⁻ x : ℝ × ℝ, s.indicator (fun _ => c) x) := by
      apply (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
      rw [ae_restrict_iff' polarCoord.open_target.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      change x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi at hx
      have hx0 : 0 < x.1 := hx.1
      by_cases h : Complex.polarCoord.symm x ∈ closedBall (0 : ℂ) R
      · have hxR : x.1 ≤ R := by
          simpa [mem_closedBall, Complex.norm_polarCoord_symm, abs_of_pos hx0] using h
        have hxs : x ∈ s := ⟨⟨hx0.le, hxR⟩, Ioo_subset_Icc_self hx.2⟩
        rw [indicator_of_mem h, indicator_of_mem hxs]
        simp only [smul_eq_mul, ← ofReal_norm, norm_cauchyKernel,
          Complex.norm_polarCoord_symm, abs_of_pos hx0, c]
        rw [← ENNReal.ofReal_mul hx0.le]
        apply le_of_eq
        congr 1
        field_simp [hx0.ne', Real.pi_ne_zero]
      · rw [indicator_of_notMem h]
        simp
    _ < (∞ : ℝ≥0∞) := by
      rw [lintegral_indicator_const hs.measurableSet]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.measure_lt_top

theorem cauchyKernel_locallyIntegrable : cauchyKernel_locallyIntegrable_type := by
  change LocallyIntegrable cauchyKernel planeArea
  rw [locallyIntegrable_iff]
  intro S hS
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  exact (integrableOn_cauchyKernel_ball R).mono_set hR

private theorem cauchyPotential_eq_convolution (u : ℂ → ℂ) :
    cauchyPotential u = u ⋆[ContinuousLinearMap.mul ℝ ℂ, planeArea] cauchyKernel := by
  rfl

theorem cauchyPotential_smooth : cauchyPotential_smooth_type := by
  intro u hu hc
  change ContDiff ℝ ∞ (cauchyPotential u)
  rw [cauchyPotential_eq_convolution]
  change ContDiff ℝ ∞ (u ⋆[ContinuousLinearMap.mul ℝ ℂ] cauchyKernel)
  exact hc.contDiff_convolution_left _ hu cauchyKernel_locallyIntegrable

private theorem integrable_of_memLp_two_of_ae_zero {u : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hu : MemLp u 2 planeArea)
    (hzero : ∀ᵐ z ∂planeArea, z ∉ K → u z = 0) :
    Integrable u planeArea := by
  have : IsFiniteMeasure (planeArea.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have h : IntegrableOn u K planeArea :=
    memLp_one_iff_integrable.mp ((hu.restrict K).mono_exponent (by norm_num))
  apply (h.integrable_indicator hK.measurableSet).congr
  filter_upwards [hzero] with z hz
  by_cases hzK : z ∈ K
  · simp [hzK]
  · simp [hzK, hz hzK]

private theorem cauchyPotential_integrand_truncate {u : ℂ → ℂ} {K S : Set ℂ} {R : ℝ}
    (hR : ∀ z ∈ S, ∀ w ∈ K, z - w ∈ closedBall (0 : ℂ) R)
    (hzero : ∀ᵐ w ∂planeArea, w ∉ K → u w = 0)
    {z : ℂ} (hz : z ∈ S) :
    (fun w => u w * cauchyKernel (z - w)) =ᵐ[planeArea]
      (fun w => u w * (closedBall (0 : ℂ) R).indicator cauchyKernel (z - w)) := by
  filter_upwards [hzero] with w hw
  by_cases hwK : w ∈ K
  · rw [indicator_of_mem (hR z hz w hwK)]
  · simp [hw hwK]

private theorem dist_sub_le_radius {K S : Set ℂ} {r s : ℝ}
    (hK : K ⊆ closedBall (0 : ℂ) r) (hS : S ⊆ closedBall (0 : ℂ) s) :
    ∀ z ∈ S, ∀ w ∈ K, z - w ∈ closedBall (0 : ℂ) (s + r) := by
  intro z hz w hw
  have hz' := hS hz
  have hw' := hK hw
  simp only [mem_closedBall, dist_zero_right] at hz' hw' ⊢
  exact (norm_sub_le _ _).trans (add_le_add hz' hw')

theorem cauchyPotential_ae_integrable : cauchyPotential_ae_integrable_type := by
  intro u K hK hu hzero
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hL1 := integrable_of_memLp_two_of_ae_zero hK hu hzero
  have aux (n : ℕ) : ∀ᵐ z ∂planeArea, z ∈ closedBall (0 : ℂ) (n : ℝ) →
      Integrable (fun w => u w * cauchyKernel (z - w)) planeArea := by
    have htr := (integrableOn_cauchyKernel_ball ((n : ℝ) + r)).integrable_indicator
      measurableSet_closedBall
    filter_upwards [hL1.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ) htr] with z hz hzN
    exact hz.congr (cauchyPotential_integrand_truncate (dist_sub_le_radius hr Subset.rfl)
      hzero hzN).symm
  filter_upwards [ae_all_iff.mpr aux] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (by simpa using hn.le)


theorem cauchyPotential_decay : cauchyPotential_decay_type := by
  intro u hu hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hi : Integrable u planeArea := hu.continuous.integrable_of_hasCompactSupport hc
  refine Asymptotics.isBigO_iff.mpr ⟨(2 / Real.pi) * (∫ w, ‖u w‖ ∂planeArea), ?_⟩
  change ∀ᶠ z : ℂ in cocompact ℂ, ‖cauchyPotential u z‖ ≤ _ * ‖‖z‖⁻¹‖
  have hlarge : ∀ᶠ z : ℂ in cocompact ℂ, max 1 (2 * R) ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with z hz
  have hzp : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
  have hb : ∀ w ∈ tsupport u, ‖cauchyKernel (z - w)‖ ≤ (2 / Real.pi) * ‖z‖⁻¹ := by
    intro w hw
    have hwR : ‖w‖ ≤ R := by simpa using hR hw
    have hdist : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa using norm_add_le (z - w) w
    have hhalf : ‖z‖ / 2 ≤ ‖z - w‖ := by
      have hh : 2 * R ≤ ‖z‖ := (le_max_right _ _).trans hz
      linarith
    rw [norm_cauchyKernel]
    calc
      _ ≤ (Real.pi * (‖z‖ / 2))⁻¹ :=
        inv_anti₀ (mul_pos Real.pi_pos (by positivity)) (mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le)
      _ = _ := by field_simp
  have hib : Integrable (fun w => ((2 / Real.pi) * ‖z‖⁻¹) * ‖u w‖) planeArea :=
    hi.norm.const_mul _
  calc
    ‖cauchyPotential u z‖ ≤ ∫ w, ((2 / Real.pi) * ‖z‖⁻¹) * ‖u w‖ ∂planeArea := by
      apply norm_integral_le_of_norm_le hib
      refine Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ tsupport u
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hw]
    _ = _ := by rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]; ring


private theorem ennreal_half_pow_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Weighted Cauchy–Schwarz in the form used for convolution by an integrable kernel. -/
private theorem lintegral_mul_sq_le {a b : ℂ → ℝ≥0∞}
    (ha : AEMeasurable a planeArea) (hb : AEMeasurable b planeArea) :
    (∫⁻ x, a x * b x ∂planeArea) ^ 2 ≤
      (∫⁻ x, a x ∂planeArea) * (∫⁻ x, a x * (b x)^2 ∂planeArea) := by
  let c : ℂ → ℝ≥0∞ := fun x => a x ^ (1 / 2 : ℝ)
  have hc : AEMeasurable c planeArea := ha.pow_const _
  have hc2 (x : ℂ) : c x ^ (2 : ℕ) = a x := ennreal_half_pow_sq _
  have hc' (x : ℂ) : c x * c x = a x := by rw [← pow_two, hc2]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq planeArea
    Real.HolderConjugate.two_two hc (hc.mul hb)
  have h' : (∫⁻ x, a x * b x ∂planeArea) ≤
      (∫⁻ x, a x ∂planeArea) ^ (1 / 2 : ℝ) *
      (∫⁻ x, a x * b x ^ (2 : ℕ) ∂planeArea) ^ (1 / 2 : ℝ) := by
    convert h using 1
    · apply lintegral_congr
      intro x
      change a x * b x = c x * (c x * b x)
      rw [← mul_assoc, hc']
    · simp only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, hc2]
  calc
    _ ≤ ((∫⁻ x, a x ∂planeArea) ^ (1 / 2 : ℝ) *
          (∫⁻ x, a x * b x ^ (2 : ℕ) ∂planeArea) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' h' _
    _ = _ := by rw [mul_pow, ennreal_half_pow_sq, ennreal_half_pow_sq]

private theorem eLpNorm_two_sq {f : ℂ → ℂ} {μ : Measure ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ennreal_half_pow_sq _

private theorem convolution_l2_bound {k u : ℂ → ℂ}
    (hk : Integrable k (volume : Measure ℂ)) (hu : MemLp u 2 (volume : Measure ℂ)) :
    eLpNorm (u ⋆[ContinuousLinearMap.mul ℝ ℂ] k) 2 volume ≤
      eLpNorm k 1 volume * eLpNorm u 2 volume := by
  let μ : Measure ℂ := volume
  let M : ℝ≥0∞ := ∫⁻ w, ‖k w‖ₑ ∂μ
  have hb (z : ℂ) : ‖(u ⋆[ContinuousLinearMap.mul ℝ ℂ] k) z‖ₑ ^ 2 ≤
      M * ∫⁻ w, ‖k w‖ₑ * ‖u (z - w)‖ₑ ^ 2 ∂μ := by
    rw [convolution_eq_swap]
    change ‖∫ w, u (z - w) * k w ∂μ‖ₑ ^ (2 : ℕ) ≤ _
    apply (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
    simp only [enorm_mul, mul_comm ‖u (_ - _)‖ₑ]
    exact lintegral_mul_sq_le hk.aestronglyMeasurable.enorm
      (hu.aestronglyMeasurable.comp_measurePreserving (μ.measurePreserving_sub_left z)).enorm
  have hf : AEMeasurable (fun zw : ℂ × ℂ => ‖k zw.2‖ₑ * ‖u (zw.1 - zw.2)‖ₑ ^ (2 : ℕ))
      (μ.prod μ) :=
    hk.aestronglyMeasurable.comp_snd.enorm.mul
      ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)).enorm.pow_const _)
  have hdouble :
      (∫⁻ z, ∫⁻ w, ‖k w‖ₑ * ‖u (z - w)‖ₑ ^ (2 : ℕ) ∂μ ∂μ) =
        M * (∫⁻ z, ‖u z‖ₑ ^ (2 : ℕ) ∂μ) := by
    rw [lintegral_lintegral_swap hf]
    calc
      _ = ∫⁻ w, ‖k w‖ₑ * (∫⁻ z, ‖u z‖ₑ ^ (2 : ℕ) ∂μ) ∂μ := by
        apply lintegral_congr
        intro w
        have hm := measurePreserving_sub_right μ w
        have ha : AEMeasurable (fun z => ‖u (z - w)‖ₑ ^ (2 : ℕ)) μ :=
          (hu.aestronglyMeasurable.comp_measurePreserving hm).enorm.pow_const _
        rw [lintegral_const_mul'' _ ha]
        congr 1
        exact hm.lintegral_comp_emb (MeasurableEquiv.subRight w).measurableEmbedding (fun z : ℂ => ‖u z‖ₑ ^ (2 : ℕ))
      _ = _ := lintegral_mul_const'' _ hk.aestronglyMeasurable.enorm
  suffices h : eLpNorm (u ⋆[ContinuousLinearMap.mul ℝ ℂ] k) 2 μ ^ (2 : ℕ) ≤
      (eLpNorm k 1 μ * eLpNorm u 2 μ) ^ (2 : ℕ) from
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa only [ENNReal.rpow_two] using h)
  rw [eLpNorm_two_sq (hu.aestronglyMeasurable.convolution _ hk.aestronglyMeasurable),
    mul_pow, eLpNorm_two_sq hu.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable]
  calc
    _ ≤ (∫⁻ z, M * (∫⁻ w, ‖k w‖ₑ * ‖u (z - w)‖ₑ ^ (2 : ℕ) ∂μ) ∂μ) :=
      lintegral_mono hb
    _ = _ := by
      rw [lintegral_const_mul'' _ hf.lintegral_prod_right', hdouble]
      simp [M, μ, pow_two, mul_assoc]


private theorem cauchyPotential_sub_ae {u v : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hu : MemLp u 2 planeArea) (hv : MemLp v 2 planeArea)
    (hu0 : ∀ᵐ w ∂planeArea, w ∉ K → u w = 0)
    (hv0 : ∀ᵐ w ∂planeArea, w ∉ K → v w = 0) :
    cauchyPotential (u - v) =ᵐ[planeArea] cauchyPotential u - cauchyPotential v := by
  filter_upwards [cauchyPotential_ae_integrable u K hK hu hu0,
    cauchyPotential_ae_integrable v K hK hv hv0] with z hzu hzv
  change (∫ w, (u w - v w) * cauchyKernel (z - w) ∂planeArea) =
    (∫ w, u w * cauchyKernel (z - w) ∂planeArea) -
      ∫ w, v w * cauchyKernel (z - w) ∂planeArea
  simp_rw [sub_mul]
  exact integral_sub hzu hzv

theorem cauchyPotential_local_l2 : cauchyPotential_local_l2_type := by
  intro K S hK hS
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨s, hs⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  let k := (closedBall (0 : ℂ) (s + r)).indicator cauchyKernel
  have hk : Integrable k volume :=
    (integrableOn_cauchyKernel_ball (s + r)).integrable_indicator measurableSet_closedBall
  have hkn : eLpNorm k 1 volume ≠ (∞ : ℝ≥0∞) :=
    (memLp_one_iff_integrable.mpr hk).eLpNorm_lt_top.ne
  let C := (eLpNorm k 1 volume).toNNReal
  have hC : (C : ℝ≥0∞) = eLpNorm k 1 volume := ENNReal.coe_toNNReal hkn
  refine ⟨C, fun u v hu hv hu0 hv0 => ?_⟩
  have trunc {f : ℂ → ℂ} (hf0 : ∀ᵐ w ∂planeArea, w ∉ K → f w = 0) :
      cauchyPotential f =ᵐ[planeArea.restrict S] f ⋆[ContinuousLinearMap.mul ℝ ℂ] k := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hS.measurableSet]
    exact Eventually.of_forall fun z hz =>
      integral_congr_ae (cauchyPotential_integrand_truncate (dist_sub_le_radius hr hs) hf0 hz)
  have estimate {f : ℂ → ℂ} (hf : MemLp f 2 planeArea)
      (hf0 : ∀ᵐ w ∂planeArea, w ∉ K → f w = 0) :
      eLpNorm (cauchyPotential f) 2 (planeArea.restrict S) ≤ C * eLpNorm f 2 planeArea := by
    rw [eLpNorm_congr_ae (trunc hf0), hC]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (convolution_l2_bound hk hf)
  have hum : MemLp (cauchyPotential u) 2 (planeArea.restrict S) :=
    (estimate hu hu0).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top)
  refine ⟨hum, ?_⟩
  · rw [← eLpNorm_congr_ae ((cauchyPotential_sub_ae hK hu hv hu0 hv0).filter_mono
      (ae_mono Measure.restrict_le_self))]
    apply estimate (hu.sub hv)
    filter_upwards [hu0, hv0] with w hw hw' h
    simp [hw h, hw' h]


private def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerBar (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I)

private theorem dbar_continuous {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (dbar f) := by
  have h := hf.continuous_fderiv one_ne_zero
  unfold dbar wirtingerBar Specs.YeChenExp.WeakData.wirtingerBar
  fun_prop

private theorem dbar_tsupport_subset {f : ℂ → ℂ} : tsupport (dbar f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hd : fderiv ℝ f z = 0 := by
    by_contra h'
    exact h (support_fderiv_subset ℝ h')
  exact hz (by simp [dbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, hd])

private theorem hasDerivAt_cauchyKernel {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt cauchyKernel (-((Real.pi : ℂ) * z ^ 2)⁻¹) z := by
  change HasDerivAt (fun z : ℂ => 1 / ((Real.pi : ℂ) * z)) _ z
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
    ((hasDerivAt_id z).inv hz).const_mul ((Real.pi : ℂ)⁻¹)

private theorem dbar_mul_kernel {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : z ≠ 0) :
    dbar (fun w => f w * cauchyKernel w) z = cauchyKernel z * dbar f z := by
  have hk := (hasDerivAt_cauchyKernel hz).hasFDerivAt.restrictScalars ℝ
  have hd := (hf.hasFDerivAt.mul hk).fderiv
  unfold dbar wirtingerBar Specs.YeChenExp.WeakData.wirtingerBar
  change fderiv ℝ (fun w => f w * cauchyKernel w) z = _ at hd
  rw [hd]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

open Specs.YeChenExp.GreenIntegral in
private theorem cauchy_annulus_re {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hfR : ∀ z ∈ sphere (0 : ℂ) R, f z = 0) :
    (∫ z in ball (0 : ℂ) R \ closedBall 0 r,
      (cauchyKernel z * dbar f z).re ∂planeArea) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap 0 r θ) / (Real.pi : ℂ)).re) / 2 := by
  let g : ℂ → ℂ := fun z => f z * cauchyKernel z
  let V : ℂ → ℂ := fun z => star (g z)
  let U : Set ℂ := ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : ContDiffOn ℝ 1 V U := by
    have hk : ContDiffOn ℝ 1 cauchyKernel U := by
      change ContDiffOn ℝ 1 (fun z : ℂ => 1 / ((Real.pi : ℂ) * z)) U
      simp only [one_div]
      apply (contDiffOn_const.mul contDiffOn_id).fun_inv
      intro w hw
      exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by simpa [U] using hw)
    exact Complex.conjCLE.contDiff.contDiffOn.comp (hf.contDiffOn.mul hk) (mapsTo_univ _ _)
  have hexc : excisedDisk 0 R (fun _ : Fin 1 => 0) (fun _ => r) =
      ball (0 : ℂ) R \ closedBall 0 r := by
    simp [excisedDisk, exciseClosedDisks, iUnion_const]
  have hh : InteriorHoles 0 R (fun _ : Fin 1 => 0) (fun _ => r) := by
    refine ⟨fun _ => ⟨hr, closedBall_subset_ball hrR⟩, ?_⟩
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hcl : closure (excisedDisk 0 R (fun _ : Fin 1 => 0) (fun _ => r)) ⊆ U := by
    rw [hexc]
    have hc : IsClosed {z : ℂ | r ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hsub : ball (0 : ℂ) R \ closedBall 0 r ⊆ {z : ℂ | r ≤ ‖z‖} := by
      intro z hz
      exact le_of_lt (by simpa [mem_closedBall, not_le] using hz.2)
    intro z hz
    have hz' := closure_minimal hsub hc hz
    intro h
    change r ≤ ‖z‖ at hz'
    rw [mem_singleton_iff.mp h, norm_zero] at hz'
    exact hr.not_ge hz'
  have hG := excisedDiskDivergence 1 0 R (fun _ => 0) (fun _ => r) U V
    (hr.trans hrR) hh hU hcl hV
  rw [hexc, Fin.sum_univ_one] at hG
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) R \ closedBall 0 r) :
      divergence V z = 2 * (cauchyKernel z * dbar f z).re := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.2 (mem_closedBall_self hr.le)
    have hg := (hf.differentiable one_ne_zero z).hasFDerivAt.mul
      ((hasDerivAt_cauchyKernel hz0).hasFDerivAt.restrictScalars ℝ)
    have hF : fderiv ℝ V z = Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ g z) := by
      exact (Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
        hg.differentiableAt.hasFDerivAt).fderiv
    have hdb := congrArg Complex.re (dbar_mul_kernel (hf.differentiable one_ne_zero z) hz0)
    change (dbar g z).re = _ at hdb
    rw [← hdb]
    simp [divergence, hF, dbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar,
      Complex.mul_re]
    ring
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) hdiv,
    integral_const_mul] at hG
  have hflux (s : ℝ) (θ : ℝ) :
      fluxForm V (circleMap 0 s θ) (deriv (circleMap 0 s) θ) =
        (g (circleMap 0 s θ) * circleMap 0 s θ).re := by
    simp [V, fluxForm, deriv_circleMap, Complex.mul_re, Complex.mul_im,
      smul_eq_mul]
  have hrad {s : ℝ} (hs : 0 < s) (θ : ℝ) :
      g (circleMap 0 s θ) * circleMap 0 s θ = f (circleMap 0 s θ) / (Real.pi : ℂ) := by
    have hc : circleMap 0 s θ ≠ 0 := by
      simp [circleMap, hs.ne', Complex.exp_ne_zero]
    dsimp [g, cauchyKernel, Specs.YeChenExp.CauchyKernel.cauchyKernel]
    field_simp
  have ho (θ : ℝ) : f (circleMap 0 R θ) = 0 := by
    apply hfR
    rw [mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos (hr.trans hrR)]
  simp only [circleFormIntegral, hflux, hrad hr, hrad (hr.trans hrR), ho,
    zero_div, Complex.zero_re, intervalIntegral.integral_zero, zero_sub] at hG
  linarith


private theorem compactSupport_dbar {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dbar f) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) dbar_tsupport_subset

private theorem integrable_kernel_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    Integrable (fun z => cauchyKernel z * dbar f z) planeArea :=
  LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
    cauchyKernel_locallyIntegrable (dbar_continuous hf) (compactSupport_dbar hc)

private theorem cauchy_fundamental_re {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    -(∫ z, (cauchyKernel z * dbar f z).re ∂planeArea) = (f 0).re := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max 1 (R₀ + 1)
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRR : R₀ < R := (lt_add_one _).trans_le (le_max_right _ _)
  have hsup : tsupport f ⊆ ball (0 : ℂ) R := hR₀.trans (closedBall_subset_ball hRR)
  have hzR : ∀ z ∉ ball (0 : ℂ) R, f z = 0 :=
    fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hsup h))
  let l := 𝓝[Ioo (0 : ℝ) R] 0
  have : l.NeBot := left_nhdsWithin_Ioo_neBot hR0
  let F : ℂ → ℝ := fun z => (cauchyKernel z * dbar f z).re
  have hF : Integrable F planeArea :=
    Complex.reCLM.integrable_comp (integrable_kernel_dbar hf hc)
  have ht : Tendsto (fun r : ℝ => ∫ z in ball (0 : ℂ) R \ closedBall 0 r, F z ∂planeArea)
      l (𝓝 (∫ z, F z ∂planeArea)) := by
    simp_rw [← integral_indicator (measurableSet_ball.diff measurableSet_closedBall)]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    · exact Eventually.of_forall fun r => hF.aestronglyMeasurable.indicator
        (measurableSet_ball.diff measurableSet_closedBall)
    · exact Eventually.of_forall fun r => Eventually.of_forall fun z =>
        norm_indicator_le_norm_self _ _
    · exact hF.norm
    · have hne : ∀ᵐ z ∂planeArea, z ≠ (0 : ℂ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with z hz
      apply tendsto_const_nhds.congr'
      by_cases hb : z ∈ ball (0 : ℂ) R
      · have hd : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hsmall : ∀ᶠ r in l, r < ‖z‖ :=
          (continuousWithinAt_id : ContinuousWithinAt (fun r : ℝ => r) (Ioo 0 R) 0)
            (Iio_mem_nhds hd)
        filter_upwards [hsmall] with r hr
        rw [indicator_of_mem]
        exact ⟨hb, by simpa [mem_closedBall] using hr⟩
      · have hzF : F z = 0 := by
          have hdz : dbar f z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hb (hsup (dbar_tsupport_subset h)))
          simp [F, hdz]
        exact Eventually.of_forall fun r => by
          change F z = (ball (0 : ℂ) R \ closedBall 0 r).indicator F z
          rw [indicator_of_notMem (show z ∉ ball (0 : ℂ) R \ closedBall 0 r from
            fun h => hb h.1), hzF]
  have he : (fun r : ℝ => ∫ z in ball (0 : ℂ) R \ closedBall 0 r, F z ∂planeArea)
      =ᶠ[l] fun r => -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f (circleMap 0 r θ) / (Real.pi : ℂ)).re) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact cauchy_annulus_re hf hr.1 hr.2
      (fun z hz => hzR z (fun hz' => (mem_ball.mp hz').ne (mem_sphere.mp hz)))
  let G : ℝ → ℝ → ℝ := fun r θ => (f (circleMap 0 r θ) / (Real.pi : ℂ)).re
  obtain ⟨M, hM⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hcG (θ : ℝ) : Continuous fun r => G r θ := by unfold G circleMap; fun_prop
  have hcG' (r : ℝ) : Continuous (G r) := by unfold G circleMap; fun_prop
  have hGC : ContinuousAt (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), G r θ) 0 := by
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M / Real.pi)
    · exact Eventually.of_forall fun r => (hcG' r).aestronglyMeasurable
    · refine Eventually.of_forall fun r => Eventually.of_forall fun θ _ => ?_
      change |(f (circleMap 0 r θ) / (Real.pi : ℂ)).re| ≤ M / Real.pi
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact div_le_div_of_nonneg_right (hM (mem_range_self _)) Real.pi_pos.le
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ => (hcG θ).continuousAt
  have hlim : Tendsto (fun r : ℝ => -(∫ θ in (0 : ℝ)..(2 * Real.pi), G r θ) / 2)
      l (𝓝 (-(f 0).re)) := by
    have h := (hGC.continuousWithinAt (s := Ioo 0 R)).neg.div_const 2
    have hvalue : -(∫ θ in (0 : ℝ)..(2 * Real.pi), G 0 θ) / 2 = -(f 0).re := by
      simp only [G, circleMap, Complex.ofReal_zero, zero_mul, zero_add, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, Complex.div_ofReal_re]
      field_simp [Real.pi_ne_zero]
    rw [← hvalue]
    exact h
  have hh := tendsto_nhds_unique (ht.congr' he) hlim
  linarith

private theorem dbar_const_mul {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (a : ℂ) :
    dbar (fun w => a * f w) z = a * dbar f z := by
  have h := (hf.hasFDerivAt.const_mul a).fderiv
  simp only [dbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, h,
    smul_apply, smul_eq_mul]
  ring

theorem cauchyKernel_fundamental : cauchyKernel_fundamental_type := by
  intro f hf
  have h1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hc := hf.2.1
  have hi := integrable_kernel_dbar h1 hc
  change -(∫ z, cauchyKernel z * dbar f z ∂planeArea) = f 0
  apply Complex.ext
  · have h := integral_re hi
    change (∫ z, (cauchyKernel z * dbar f z).re ∂planeArea) = (∫ z, cauchyKernel z * dbar f z ∂planeArea).re at h
    rw [Complex.neg_re, ← h]
    exact cauchy_fundamental_re h1 hc
  · have hIc : HasCompactSupport (fun z => Complex.I * f z) :=
      hc.mul_left
    have him := cauchy_fundamental_re (contDiff_const.mul h1 : ContDiff ℝ 1 fun z => Complex.I * f z)
      hIc
    have he (z : ℂ) :
        (cauchyKernel z * dbar (fun w => Complex.I * f w) z).re =
          -(cauchyKernel z * dbar f z).im := by
      rw [dbar_const_mul (h1.differentiable one_ne_zero z), ← mul_left_comm]
      simp [Complex.mul_re]
    simp_rw [he, integral_neg, neg_neg, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub] at him
    have h := integral_im hi
    change (∫ z, (cauchyKernel z * dbar f z).im ∂planeArea) = (∫ z, cauchyKernel z * dbar f z ∂planeArea).im at h
    rw [Complex.neg_im, ← h]
    simpa only [neg_neg] using congrArg Neg.neg him


private theorem dbar_translate {f : ℂ → ℂ} (hf : Differentiable ℝ f) (w z : ℂ) :
    dbar (fun x => f (x + w)) z = dbar f (z + w) := by
  have hd := (hf (z + w)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const w)
  have h : fderiv ℝ (fun x => f (x + w)) z = fderiv ℝ f (z + w) := by
    simpa [Function.comp_def] using hd.fderiv
  simp only [dbar, h]

private theorem cauchyKernel_translate {φ : ℂ → ℂ} (hφ : IsWeakTest univ φ) (w : ℂ) :
    (∫ z, cauchyKernel (z - w) * dbar φ z ∂planeArea) = -φ w := by
  let ψ : ℂ → ℂ := fun z => φ (z + w)
  have hs : ContDiff ℝ ∞ ψ :=
    hφ.1.comp (contDiff_id.add contDiff_const)
  have hc : HasCompactSupport ψ := hφ.2.1.comp_homeomorph (Homeomorph.addRight w)
  have hfund := cauchyKernel_fundamental ψ ⟨hs, hc, subset_univ _⟩
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have he : (∫ z, cauchyKernel (z - w) * dbar φ z ∂planeArea) =
      ∫ z, cauchyKernel z * dbar ψ z ∂planeArea := by
    rw [← integral_add_right_eq_self (fun z => cauchyKernel (z - w) * dbar φ z) w]
    congr 1
    funext z
    rw [add_sub_cancel_right, dbar_translate hφd]
  rw [he]
  change -(∫ z, cauchyKernel z * dbar ψ z ∂planeArea) = ψ 0 at hfund
  simpa [ψ] using congrArg Neg.neg hfund

theorem cauchyPotential_dbar : cauchyPotential_dbar_type := by
  intro u K hK hu hu0
  have hL1 := integrable_of_memLp_two_of_ae_zero hK hu hu0
  have hloc : LocallyIntegrable (cauchyPotential u) planeArea := by
    refine locallyIntegrable_iff.mpr fun S hS => ?_
    have hfinite : IsFiniteMeasure (planeArea.restrict S) :=
      isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    obtain ⟨C, hC⟩ := cauchyPotential_local_l2 K S hK hS
    have h := (hC u u hu hu hu0 hu0).1
    exact memLp_one_iff_integrable.mp (h.mono_exponent (by norm_num))
  refine ⟨isOpen_univ, hloc.locallyIntegrableOn _, hL1.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ hφ
  simp only [Measure.restrict_univ]
  change (∫ z, u z * φ z ∂planeArea) =
    -(∫ z, cauchyPotential u z * dbar φ z ∂planeArea)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  let P : ℂ × ℂ → ℂ := fun zw => (u zw.2 * cauchyKernel (zw.1 - zw.2)) * dbar φ zw.1
  have hP : Integrable P (planeArea.prod planeArea) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨s, hs⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : ℂ)
    let k := (closedBall (0 : ℂ) (s + r)).indicator cauchyKernel
    have hk : Integrable k planeArea :=
      (integrableOn_cauchyKernel_ball (s + r)).integrable_indicator measurableSet_closedBall
    have htr := hL1.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hk
    have hc := dbar_continuous hφ1
    obtain ⟨M, hM⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (compactSupport_dbar hφ.2.1).norm
    have hprod : Integrable (fun zw : ℂ × ℂ => (u zw.2 * k (zw.1 - zw.2)) * dbar φ zw.1)
        (planeArea.prod planeArea) := by
      refine (htr.norm.mul_const M).mono' ?_ ?_
      · exact htr.aestronglyMeasurable.mul (hc.comp continuous_fst).aestronglyMeasurable
      · exact Eventually.of_forall fun zw => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM (mem_range_self _)) (norm_nonneg _)
    have hq : QuasiMeasurePreserving (@Prod.snd ℂ ℂ) (planeArea.prod planeArea) planeArea :=
      Measure.quasiMeasurePreserving_snd
    apply hprod.congr
    filter_upwards [hq.tendsto_ae.eventually hu0] with zw hzw
    by_cases hz : zw.1 ∈ tsupport φ
    · by_cases hw : zw.2 ∈ K
      · rw [show k (zw.1 - zw.2) = cauchyKernel (zw.1 - zw.2) from
          indicator_of_mem (dist_sub_le_radius hr hs _ hz _ hw) _]
      · have hz0 : u zw.2 = 0 := hzw hw
        simp [P, hz0]
    · have hd0 := image_eq_zero_of_notMem_tsupport (f := dbar φ)
        (fun h => hz (dbar_tsupport_subset h))
      simp [P, hd0]
  have hswap := integral_integral_swap (f := fun z w => P (z, w)) hP
  have hfirst (z : ℂ) : (∫ w, P (z, w) ∂planeArea) = cauchyPotential u z * dbar φ z := by
    change (∫ w, (u w * cauchyKernel (z - w)) * dbar φ z ∂planeArea) =
      (∫ w, u w * cauchyKernel (z - w) ∂planeArea) * dbar φ z
    exact integral_mul_const _ _
  have hsecond (w : ℂ) : (∫ z, P (z, w) ∂planeArea) = -(u w * φ w) := by
    simp only [P, mul_assoc, integral_const_mul, cauchyKernel_translate hφ, mul_neg]
  simp_rw [hfirst, hsecond, integral_neg] at hswap
  simpa only [neg_neg] using congrArg Neg.neg hswap.symm


private theorem integral_fderiv_zero {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    (∫ w, fderiv ℝ u w ∂planeArea) = 0 := by
  have hcont := hu.continuous_fderiv one_ne_zero
  have hd : Integrable (fderiv ℝ u) planeArea := hcont.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  ext1 v
  rw [ContinuousLinearMap.integral_apply hd]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := planeArea) (f := fun _ : ℂ => 1) (g := u) (v := v)
    (by simp) (by simpa using ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hd))
    (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun w _ => hu.differentiable one_ne_zero w)
  simpa using h

private theorem fderiv_cauchyPotential_eq {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (z : ℂ) :
    fderiv ℝ (cauchyPotential u) z =
      ∫ w, cauchyKernel (z - w) • fderiv ℝ u w ∂planeArea := by
  rw [cauchyPotential_eq_convolution]
  have h := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
    hu (show LocallyIntegrable cauchyKernel volume from cauchyKernel_locallyIntegrable) z
  change fderiv ℝ (u ⋆[ContinuousLinearMap.mul ℝ ℂ] cauchyKernel) z = _
  rw [h.fderiv, convolution_def]
  congr 1
  funext w
  ext1 v
  simp [mul_comm]

private theorem norm_cauchyKernel_sub_le {z w : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hz : 0 < ‖z‖) (hzR : 2 * R ≤ ‖z‖) (hwR : ‖w‖ ≤ R) :
    ‖cauchyKernel (z - w) - cauchyKernel z‖ ≤
      (2 * R / Real.pi) / ‖z‖ ^ 2 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hhalf : ‖z‖ / 2 ≤ ‖z - w‖ := by
    have hh : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
    linarith
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwz : z - w ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖z‖ / 2).trans_le hhalf)
  have he : cauchyKernel (z - w) - cauchyKernel z =
      w / ((Real.pi : ℂ) * (z - w) * z) := by
    change 1 / ((Real.pi : ℂ) * (z - w)) - 1 / ((Real.pi : ℂ) * z) = _
    field_simp
    ring
  rw [he]
  simp only [norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ R / (Real.pi * (‖z‖ / 2) * ‖z‖) := by
      apply div_le_div₀ hR hwR (by positivity)
      gcongr
    _ = _ := by field_simp

private theorem cauchyPotential_fderiv_bound {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) {R : ℝ} (hR : 0 ≤ R)
    (hs : tsupport u ⊆ closedBall (0 : ℂ) R)
    {z : ℂ} (hz : 0 < ‖z‖) (hzR : 2 * R ≤ ‖z‖) :
    ‖fderiv ℝ (cauchyPotential u) z‖ ≤
      ((2 * R / Real.pi) * ∫ w, ‖fderiv ℝ u w‖ ∂planeArea) / ‖z‖ ^ 2 := by
  let g := fderiv ℝ u
  have hgc : HasCompactSupport g := hc.fderiv ℝ
  have hg := hu.continuous_fderiv one_ne_zero
  have hgi : Integrable g planeArea := hg.integrable_of_hasCompactSupport hgc
  let k : ℂ → ℂ := fun w => cauchyKernel (z - w)
  have hki : LocallyIntegrable k planeArea := by
    have hb : LocallyIntegrable cauchyKernel (volume : Measure ℂ) := cauchyKernel_locallyIntegrable
    rw [locallyIntegrable_iff]
    intro S hS
    let e := Homeomorph.subLeft z
    have hm := (volume : Measure ℂ).measurePreserving_sub_left z
    exact (hm.integrableOn_image e.toMeasurableEquiv.measurableEmbedding).mp
      (hb.integrableOn_isCompact (hS.image e.continuous))
  have hkg : Integrable (fun w => k w • g w) planeArea :=
    hki.integrable_smul_right_of_hasCompactSupport hg hgc
  have he : fderiv ℝ (cauchyPotential u) z =
      ∫ w, (k w - cauchyKernel z) • g w ∂planeArea := by
    rw [fderiv_cauchyPotential_eq hu hc]
    simp_rw [sub_smul]
    have hconst : Integrable (fun w => cauchyKernel z • g w) planeArea := by
      change Integrable (cauchyKernel z • g) planeArea
      exact hgi.smul _
    have hintegral : (∫ w, cauchyKernel z • g w ∂planeArea) = 0 := by
      rw [hgi.integral_smul (cauchyKernel z)]
      change cauchyKernel z • (∫ w, fderiv ℝ u w ∂planeArea) = 0
      rw [integral_fderiv_zero hu hc, smul_zero]
    rw [integral_sub hkg hconst, hintegral, sub_zero]
  rw [he]
  calc
    _ ≤ ∫ w, ((2 * R / Real.pi) / ‖z‖ ^ 2) * ‖g w‖ ∂planeArea := by
      refine norm_integral_le_of_norm_le (hgi.norm.const_mul _) (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ tsupport u
      · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_cauchyKernel_sub_le hR hz hzR (by simpa using hs hw)) (norm_nonneg _))
      · have hgw : g w = 0 := by
          by_contra h
          exact hw (support_fderiv_subset ℝ h)
        simp [hgw]
    _ = _ := by rw [integral_const_mul]; ring

theorem cauchyPotential_derivatives_l2 : cauchyPotential_derivatives_l2_type := by
  intro u hu hc
  let D := fderiv ℝ (cauchyPotential u)
  have h1 : ContDiff ℝ 1 (cauchyPotential u) := (cauchyPotential_smooth u hu hc).of_le (by simp)
  have hD : Continuous D := h1.continuous_fderiv one_ne_zero
  change MemLp D 2 planeArea
  rw [memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable]
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hs : tsupport u ⊆ closedBall (0 : ℂ) R := hR₀.trans (closedBall_subset_closedBall (le_max_right _ _))
  let B := (2 * R / Real.pi) * ∫ w, ‖fderiv ℝ u w‖ ∂planeArea
  have hB : 0 ≤ B := mul_nonneg (by dsimp [R]; positivity) (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).bddAbove_image hD.norm.continuousOn
  have hm (z : ℂ) (hz : ‖z‖ ≤ 2 * R) : ‖D z‖ ≤ max M 0 :=
    (hM ⟨z, by simpa using hz, rfl⟩).trans (le_max_left _ _)
  let C := max (max M 0 * (1 + (2 * R)^2)) (2 * B)
  have hC : 0 ≤ C := (mul_nonneg (le_max_right _ _) (by positivity)).trans (le_max_left _ _)
  have hbound (z : ℂ) : ‖D z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases hz : ‖z‖ ≤ 2 * R
    · exact (mul_le_mul (hm z hz)
        (by gcongr) (by positivity) (le_max_right _ _)).trans (le_max_left _ _)
    · have hz1 : 1 ≤ ‖z‖ := by linarith [lt_of_not_ge hz]
      have h := cauchyPotential_fderiv_bound (hu.of_le (by simp)) hc
        (zero_le_one.trans hR) hs (zero_lt_one.trans_le hz1) (le_of_not_ge hz)
      change ‖D z‖ ≤ B / ‖z‖ ^ 2 at h
      have hmult := (le_div_iff₀ (by positivity : (0 : ℝ) < ‖z‖ ^ 2)).mp h
      have hle : ‖D z‖ * (1 + ‖z‖ ^ 2) ≤ 2 * (‖D z‖ * ‖z‖ ^ 2) := by
        nlinarith [mul_nonneg (norm_nonneg (D z)) (mul_nonneg (sub_nonneg.mpr hz1)
          (show 0 ≤ ‖z‖ + 1 by positivity))]
      exact hle.trans ((mul_le_mul_of_nonneg_left hmult (by norm_num)).trans (le_max_right _ _))
  have hj : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ ^ (2 : ℕ)) planeArea := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4)
      (by norm_num [Complex.finrank_real_complex])
    convert h using 1
    funext z
    rw [show (- (4 : ℝ) / 2) = -(2 : ℝ) by norm_num, Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
  refine (hj.const_mul (C ^ 2)).mono' (hD.norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2

end YeChenExp
