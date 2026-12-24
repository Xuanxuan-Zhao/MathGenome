import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.CauchyKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import MathGenome.Internal.FourierSobolev.P102.U2.Young

open MeasureTheory Set Filter TopologicalSpace Metric Function
open scoped ContDiff ENNReal Topology Convolution
open YeChenII.DiskSpec (planeArea)
open YeChenII.QcSpec (planeDz planeDbar planePartial wirtingerZ wirtingerBar PlaneTest)

noncomputable section

namespace YeChenII.CauchyKernel

abbrev kernel := CauchyKernelSpec.kernel
abbrev transform := CauchyKernelSpec.transform

private theorem measurable_kernel : Measurable kernel := by
  unfold kernel CauchyKernelSpec.kernel
  fun_prop

private theorem norm_kernel (z : ℂ) : ‖kernel z‖ = 1 / (Real.pi * ‖z‖) := by
  simp [kernel, CauchyKernelSpec.kernel, abs_of_pos Real.pi_pos]

private theorem lintegral_kernel_ball (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ z in ball (0 : ℂ) r, ‖kernel z‖ₑ ∂planeArea) = ENNReal.ofReal (2 * r) := by
  change (∫⁻ z in ball (0 : ℂ) r, ‖kernel z‖ₑ) = _
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  let T := Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi
  calc
    _ = ∫⁻ p in Complex.polarCoord.target, T.indicator (fun _ => ENNReal.ofReal (1 / Real.pi)) p := by
      apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ T := by
        simp [T, mem_ball, dist_zero_right, abs_of_pos hp0, hp0, hp.2]
      dsimp only
      by_cases ht : p ∈ T
      · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht), smul_eq_mul, ← ofReal_norm,
          norm_kernel, Complex.norm_polarCoord_symm, abs_of_pos hp0,
          ← ENNReal.ofReal_mul hp0.le]
        congr 1
        field_simp
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hmem.mp h)), smul_zero]
    _ = ∫⁻ p in T, ENNReal.ofReal (1 / Real.pi) := by
      rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      have hs : T ⊆ Complex.polarCoord.target := fun _ h => ⟨h.1.1, h.2⟩
      rw [Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_left.mpr hs]
    _ = _ := by
      dsimp only [T]
      rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

private theorem integrableOn_kernel_ball (r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn kernel (ball (0 : ℂ) r) planeArea := by
  refine ⟨measurable_kernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_kernel_ball r hr]
  exact ENNReal.ofReal_lt_top

theorem locally_integrable : CauchyKernelSpec.locally_integrable := by
  change LocallyIntegrable kernel planeArea
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨r, hr, hsub⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  exact (integrableOn_kernel_ball r hr.le).mono_set hsub

theorem integral_norm_ball : CauchyKernelSpec.integral_norm_ball := by
  intro r hr
  have h := ofReal_integral_norm_eq_lintegral_enorm (integrableOn_kernel_ball r hr)
  rw [lintegral_kernel_ball r hr] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (by norm_num) hr)).mp h

private theorem local_L2_estimate (R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (u : ℂ → ℂ) (hu : MemLp u 2 planeArea)
    (hs : ∀ᵐ w ∂planeArea, w ∉ closedBall (0 : ℂ) S → u w = 0) :
    (∀ᵐ z ∂planeArea.restrict (ball 0 R), Integrable (fun w => kernel (z - w) * u w) planeArea) ∧
    MemLp (transform u) 2 (planeArea.restrict (ball 0 R)) ∧
    eLpNorm (transform u) 2 (planeArea.restrict (ball 0 R)) ≤
      ENNReal.ofReal (2 * (R + S)) * eLpNorm u 2 planeArea := by
  change MemLp u 2 (volume : Measure ℂ) at hu
  let k : ℂ → ℂ := (ball (0 : ℂ) (R + S)).indicator kernel
  have hi := integrableOn_kernel_ball (R + S) (by positivity)
  have hk : Integrable k planeArea := (integrable_indicator_iff measurableSet_ball).mpr hi
  have hkn : eLpNorm k 1 planeArea = ENNReal.ofReal (2 * (R + S)) := by
    rw [eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable]
    have e : (fun x => ‖k x‖ₑ) = (ball (0 : ℂ) (R + S)).indicator (fun x => ‖kernel x‖ₑ) :=
      funext fun x => by by_cases hx : x ∈ ball (0 : ℂ) (R + S) <;> simp [k, hx]
    rw [e, lintegral_indicator measurableSet_ball, lintegral_kernel_ball _ (by positivity)]
  have hy := P102.U2.Young.young (volume : Measure ℂ) (p := 1) (q := 2) (r := 2)
    le_rfl (by norm_num) (by norm_num) (by simp)
    (memLp_one_iff_integrable.mpr hk) hu
  let v := P102.U2.Young.integralConvolution planeArea k u
  have hpoint : ∀ᵐ z ∂planeArea.restrict (ball 0 R),
      (fun w => kernel (z - w) * u w) =ᵐ[planeArea] (fun w => k (z - w) * u w) := by
    rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun z hz => ?_
    filter_upwards [hs] with w hw
    by_cases h : w ∈ closedBall (0 : ℂ) S
    · have hzw : z - w ∈ ball (0 : ℂ) (R + S) := by
        rw [mem_ball, dist_zero_right] at hz ⊢
        rw [mem_closedBall, dist_zero_right] at h
        linarith [norm_sub_le z w]
      simp [k, hzw]
    · simp [hw h]
  have heq : transform u =ᵐ[planeArea.restrict (ball 0 R)] v :=
    hpoint.mono fun _ h => integral_congr_ae h
  refine ⟨?_, (hy.2.1.restrict (ball 0 R)).ae_eq heq.symm, ?_⟩
  · have hy' := ae_mono (Measure.restrict_le_self (μ := (volume : Measure ℂ))
      (s := ball 0 R)) hy.1
    filter_upwards [hy', hpoint] with _ hi he
    exact hi.congr he.symm
  · rw [eLpNorm_congr_ae heq, ← hkn]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hy.2.2.1

theorem local_L2_bound : CauchyKernelSpec.local_L2_bound := by
  intro R S hR hS u hu hs
  exact (local_L2_estimate R S hR hS u hu hs).2

theorem local_L2_continuity : CauchyKernelSpec.local_L2_continuity := by
  intro R S hR hS u v hu hv hsu hsv
  have hU := (local_L2_estimate R S hR hS u hu hsu).1
  have hV := (local_L2_estimate R S hR hS v hv hsv).1
  have heq : transform (u - v) =ᵐ[planeArea.restrict (ball 0 R)] transform u - transform v := by
    filter_upwards [hU, hV] with z hi hj
    change (∫ w, kernel (z - w) * (u w - v w) ∂planeArea) =
      (∫ w, kernel (z - w) * u w ∂planeArea) - ∫ w, kernel (z - w) * v w ∂planeArea
    simp_rw [mul_sub]
    exact integral_sub hi hj
  have hs : ∀ᵐ w ∂planeArea, w ∉ closedBall (0 : ℂ) S → (u - v) w = 0 := by
    filter_upwards [hsu, hsv] with w h1 h2 hw
    simp [h1 hw, h2 hw]
  rw [← eLpNorm_congr_ae heq]
  exact (local_L2_estimate R S hR hS (u - v) (hu.sub hv) hs).2.2


private def angularUnit (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem angularUnit_contDiff : ContDiff ℝ ∞ angularUnit := by
  unfold angularUnit
  fun_prop

private theorem norm_angularUnit (t : ℝ) : ‖angularUnit t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem angularUnit_ne_zero (t : ℝ) : angularUnit t ≠ 0 :=
  Complex.exp_ne_zero _

private theorem polar_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * angularUnit p.2 := by
  rw [Complex.polarCoord_symm_apply, angularUnit, Complex.exp_mul_I]
  simp

private theorem angularUnit_deriv (t : ℝ) :
    HasDerivAt angularUnit (angularUnit t * Complex.I) t := by
  convert ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp using 1
  · rfl
  · simp [angularUnit]

private theorem fderiv_coordinates (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  conv_lhs => rw [← hz]
  rw [map_add, map_smul, map_smul]
  simp [Complex.real_smul]

private theorem angular_combination (L : ℂ →L[ℝ] ℂ) (t : ℝ) :
    L (angularUnit t) + Complex.I * L (angularUnit t * Complex.I) =
      (angularUnit t)⁻¹ * (L 1 + Complex.I * L Complex.I) := by
  rw [fderiv_coordinates L (angularUnit t), fderiv_coordinates L (angularUnit t * Complex.I)]
  have hinv : (angularUnit t)⁻¹ = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [angularUnit, ← Complex.exp_neg]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [hinv]
  simp [angularUnit, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im]
  linear_combination (Complex.sin (t : ℂ) * L Complex.I) * Complex.I_sq

private theorem partial_eq_zero_off_support {u : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ tsupport u) : fderiv ℝ u w = 0 := by
  apply (hasFDerivAt_zero_of_eventually_const (0 : ℂ) ?_).fderiv
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hw] with x hx
  exact notMem_support.mp (fun h => hx (subset_tsupport u h))

private theorem contDiffOne {u : ℂ → ℂ} (h : ContDiff ℝ ∞ u) : ContDiff ℝ 1 u :=
  h.of_le (by simp)

private theorem radial_derivative (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => u ((s : ℂ) * angularUnit t))
      (fderiv ℝ u ((r : ℂ) * angularUnit t) (angularUnit t)) r := by
  have h := ((hasDerivAt_id r).ofReal_comp.mul_const (angularUnit t))
  convert ((contDiffOne hu).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r h using 1
  all_goals simp [Function.comp_def]

private theorem angular_derivative (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => u ((r : ℂ) * angularUnit s))
      ((r : ℂ) * fderiv ℝ u ((r : ℂ) * angularUnit t) (angularUnit t * Complex.I)) t := by
  have h := ((angularUnit_deriv t).const_mul (r : ℂ))
  have h' := ((contDiffOne hu).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t h
  convert h' using 1
  · rfl
  simp only [← Complex.real_smul, map_smul]

theorem integrable_kernel_mul_dbar {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (fun z => kernel z * planeDbar u z) planeArea := by
  have hD := (contDiffOne hu).continuous_fderiv (by decide)
  have hcont : Continuous (planeDbar u) := by
    unfold planeDbar wirtingerBar planePartial
    fun_prop
  have hcompact : HasCompactSupport (planeDbar u) := by
    refine exists_compact_iff_hasCompactSupport.mp ⟨tsupport u, hc, fun z hz => ?_⟩
    simp [planeDbar, planePartial, wirtingerBar, partial_eq_zero_off_support hz]
  have hk : LocallyIntegrable kernel planeArea := locally_integrable
  exact hk.integrable_smul_right_of_hasCompactSupport hcont hcompact

private theorem polar_average (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ z, kernel z * planeDbar u z ∂planeArea) = -u 0 := by
  obtain ⟨R, hR, hK⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  let P := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  let A := fun p : ℝ × ℝ => fderiv ℝ u ((p.1 : ℂ) * angularUnit p.2) (angularUnit p.2)
  let B := fun p : ℝ × ℝ =>
    fderiv ℝ u ((p.1 : ℂ) * angularUnit p.2) (angularUnit p.2 * Complex.I)
  have hDa := (contDiffOne hu).continuous_fderiv (by decide)
  have hE := angularUnit_contDiff.continuous
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := by dsimp [B]; fun_prop
  have hAi : IntegrableOn A P (volume : Measure (ℝ × ℝ)) :=
    (hAc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hBi : IntegrableOn B P (volume : Measure (ℝ × ℝ)) :=
    (hBc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hP : P ⊆ Complex.polarCoord.target := fun _ h => ⟨h.1.1, h.2⟩
  have hpm : MeasurableSet P := measurableSet_Ioo.prod measurableSet_Ioo
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹
  have hpolar : (∫ z, kernel z * planeDbar u z ∂planeArea) =
      ∫ p in P, c * (A p + Complex.I * B p) := by
    change (∫ z, kernel z * planeDbar u z) = _
    rw [← Complex.integral_comp_polarCoord_symm]
    have hinter : Complex.polarCoord.target ∩ P = P := inter_eq_right.mpr hP
    rw [← hinter, ← setIntegral_indicator hpm]
    apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    dsimp only
    have hpr : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    by_cases ht : p ∈ P
    · rw [indicator_of_mem ht, polar_eq]
      change (p.1 : ℂ) * (kernel _ * planeDbar u _) = _
      dsimp only [A, B]
      rw [angular_combination]
      unfold kernel CauchyKernelSpec.kernel planeDbar wirtingerBar planePartial c
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, angularUnit_ne_zero, hpr]
    · rw [indicator_of_notMem ht]
      have ho : Complex.polarCoord.symm p ∉ tsupport u := by
        intro hk
        have hm := hK hk
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp0] at hm
        exact ht ⟨⟨hp0, hm⟩, hp.2⟩
      have hz : planeDbar u (Complex.polarCoord.symm p) = 0 := by
        simp only [planeDbar, planePartial, wirtingerBar, partial_eq_zero_off_support ho]
        simp
      rw [hz, mul_zero, smul_zero]
  have hIA : (∫ p in P, A p) = (-(2 * Real.pi : ℝ) : ℂ) * u 0 := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ioo 0 R) (Ioo (-Real.pi) Real.pi) A]
    have hA' : IntegrableOn (A ∘ Prod.swap) (Ioo (-Real.pi) Real.pi ×ˢ Ioo 0 R)
        ((volume : Measure ℝ).prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      apply (integrable_swap_iff).2
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [setIntegral_prod _ (show IntegrableOn (fun p => A p.swap) _ _ from hA')]
    have hf (t : ℝ) : (∫ r in Ioo 0 R, A (r, t)) = -u 0 := by
      have hcA : Continuous (fun r : ℝ => A (r, t)) := hAc.comp (by fun_prop)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_derivative u hu r t)
          (hcA.intervalIntegrable _ _)]
      have hzero : u ((R : ℂ) * angularUnit t) = 0 := by
        apply notMem_support.mp
        intro hs
        have hm := hK (subset_tsupport u hs)
        rw [mem_ball, dist_zero_right, norm_mul, norm_angularUnit, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hR.le] at hm
        exact (lt_irrefl R) hm
      simp [hzero]
    change (∫ t in Ioo (-Real.pi) Real.pi, ∫ r in Ioo 0 R, A (r, t)) = _
    simp_rw [hf]
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi),
      Complex.real_smul, sub_neg_eq_add, two_mul]
    ring
  have hIB : (∫ p in P, B p) = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa only [← Measure.volume_eq_prod] using hBi)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have hB' : Continuous (fun t : ℝ => B (r, t)) := hBc.comp (by fun_prop)
    have hpos : 0 < r := hr.1
    have hcancel : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply (mul_left_cancel₀ hcancel)
    rw [← integral_const_mul, mul_zero, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => angular_derivative u hu r t)
        ((hB'.const_mul (r : ℂ)).intervalIntegrable _ _)]
    simp [angularUnit, Complex.exp_mul_I]
  rw [hpolar, integral_const_mul, integral_add hAi (hBi.const_mul _), integral_const_mul,
    hIA, hIB, mul_zero, add_zero]
  dsimp [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem dbar_kernel : CauchyKernelSpec.dbar_kernel := by
  intro φ
  rw [polar_average φ φ.contDiff φ.hasCompactSupport, neg_neg]

private def mult : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private theorem transform_eq_convolution (u : ℂ → ℂ) :
    transform u = kernel ⋆[mult] u := by
  funext z
  rw [convolution_eq_swap]
  rfl

private theorem integrable_kernel_partial {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (z e : ℂ) :
    Integrable (fun w => kernel w * planePartial e u (z - w)) volume := by
  let E : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e
  have hs : HasCompactSupport (planePartial e u) := (hc.fderiv ℝ).comp_left E.map_zero
  have hd : Continuous (planePartial e u) :=
    E.continuous.comp ((contDiffOne hu).continuous_fderiv (by decide))
  exact hs.convolutionExists_right mult locally_integrable hd z

private theorem transform_partial {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (z e : ℂ) :
    planePartial e (transform u) z = ∫ w, kernel w * planePartial e u (z - w) := by
  have hk : LocallyIntegrable kernel (volume : Measure ℂ) := locally_integrable
  rw [planePartial, transform_eq_convolution,
    (hc.hasFDerivAt_convolution_right mult hk (contDiffOne hu) z).fderiv,
    convolution_precompR_apply mult hk (hc.fderiv ℝ)
      ((contDiffOne hu).continuous_fderiv (by decide))]
  rfl

private theorem dbar_reflected {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (z w : ℂ) :
    planeDbar (fun x => u (z - x)) w = -planeDbar u (z - w) := by
  have hs : HasFDerivAt (fun x : ℂ => z - x) (-(ContinuousLinearMap.id ℝ ℂ)) w :=
    (hasFDerivAt_id w).const_sub z
  have hd := (((contDiffOne hu).differentiable (by decide) (z - w)).hasFDerivAt.comp w hs).fderiv
  change fderiv ℝ (fun x => u (z - x)) w = _ at hd
  simp only [planeDbar, wirtingerBar, planePartial, hd, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, map_neg]
  ring

theorem smooth_transform : CauchyKernelSpec.smooth_transform := by
  intro u hu hc
  change ContDiff ℝ ∞ (transform u) ∧ planeDbar (transform u) = u
  refine ⟨transform_eq_convolution u ▸ ?_, ?_⟩
  · exact hc.contDiff_convolution_right mult locally_integrable hu
  funext z
  have h1 := integrable_kernel_partial hu hc z 1
  have hI := integrable_kernel_partial hu hc z Complex.I
  have hφ : ContDiff ℝ ∞ (fun x => u (z - x)) := hu.comp (by fun_prop)
  have hφc : HasCompactSupport (fun x => u (z - x)) :=
    hc.comp_homeomorph (Homeomorph.subLeft z)
  have h := polar_average (fun x => u (z - x)) hφ hφc
  simp only [dbar_reflected hu, sub_zero, mul_neg, integral_neg, neg_inj] at h
  unfold planeDbar wirtingerBar planePartial at h ⊢
  change (planePartial 1 (transform u) z + Complex.I * planePartial Complex.I (transform u) z) / 2 = _
  rw [transform_partial hu hc, transform_partial hu hc, ← integral_const_mul,
    ← integral_add h1 (hI.const_mul _), ← integral_div]
  rw [← h]
  congr 1
  ext w
  unfold planePartial
  ring


private def derivativeKernel (z : ℂ) : ℂ := -(Real.pi : ℂ)⁻¹ / z ^ 2

private theorem norm_derivativeKernel (z : ℂ) :
    ‖derivativeKernel z‖ = 1 / (Real.pi * ‖z‖ ^ 2) := by
  simp [derivativeKernel, div_eq_mul_inv, abs_of_pos Real.pi_pos, mul_comm]

private theorem hasDerivAt_kernel_sub (x w : ℂ) (h : x ≠ w) :
    HasDerivAt (fun y => kernel (y - w)) (derivativeKernel (x - w)) x := by
  have hd := (((hasDerivAt_id x).sub_const w).inv (sub_ne_zero.mpr h)).const_mul
    ((Real.pi : ℂ)⁻¹)
  convert hd using 1
  · funext y
    simp [kernel, CauchyKernelSpec.kernel, mul_comm]
  · simp [derivativeKernel, div_eq_mul_inv]

private theorem transform_eq_integralOn {u : ℂ → ℂ} {K : Set ℂ}
    (hK : MeasurableSet K) (hu : support u ⊆ K) (z : ℂ) :
    transform u z = ∫ w in K, kernel (z - w) * u w ∂planeArea := by
  change (∫ w, kernel (z - w) * u w ∂planeArea) = _
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ K
  · rw [indicator_of_mem hw]
  · have hzero : u w = 0 := notMem_support.mp (fun h => hw (hu h))
    rw [indicator_of_notMem hw, hzero, mul_zero]

private theorem hasDerivAt_transform_outside {u : ℂ → ℂ} (hu : Integrable u volume)
    {S : ℝ} (hS : 0 < S) (hK : support u ⊆ closedBall (0 : ℂ) S)
    {z : ℂ} (hz : 4 * S < ‖z‖) :
    HasDerivAt (transform u)
      (∫ w in closedBall (0 : ℂ) S, derivativeKernel (z - w) * u w) z := by
  let U := ball z (‖z‖ / 4)
  let K := closedBall (0 : ℂ) S
  let μ : Measure ℂ := volume.restrict K
  have hz0 : 0 < ‖z‖ := by linarith
  have hU : U ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  have hsep {x w : ℂ} (hx : x ∈ U) (hw : w ∈ K) : ‖z‖ / 2 ≤ ‖x - w‖ := by
    have h1 : ‖z‖ ≤ ‖z - x‖ + ‖x - w‖ + ‖w‖ := by
      calc
        ‖z‖ = ‖(z - x) + ((x - w) + w)‖ := by ring_nf
        _ ≤ ‖z - x‖ + ‖x - w‖ + ‖w‖ := by
          linarith [norm_add_le (z - x) ((x - w) + w), norm_add_le (x - w) w]
    rw [show U = ball z (‖z‖ / 4) from rfl, mem_ball, dist_eq_norm, norm_sub_rev] at hx
    rw [show K = closedBall (0 : ℂ) S from rfl, mem_closedBall, dist_zero_right] at hw
    linarith
  have hk_meas (x : ℂ) : Measurable (fun w => kernel (x - w)) :=
    measurable_kernel.comp (by fun_prop)
  have hd_meas (x : ℂ) : Measurable (fun w => derivativeKernel (x - w)) := by
    unfold derivativeKernel
    fun_prop
  have hμ : ∀ᵐ w ∂μ, w ∈ K := ae_restrict_mem measurableSet_closedBall
  have hbound (x w : ℂ) (hx : x ∈ U) (hw : w ∈ K) :
      ‖derivativeKernel (x - w) * u w‖ ≤
        (1 / (Real.pi * (‖z‖ / 2) ^ 2)) * ‖u w‖ := by
    rw [norm_mul, norm_derivativeKernel]
    gcongr
    exact hsep hx hw
  have hint : Integrable (fun w => kernel (z - w) * u w) μ := by
    apply ((hu.restrict (s := K)).norm.const_mul (1 / (Real.pi * (‖z‖ / 2)))).mono'
      ((hk_meas z).aestronglyMeasurable.mul (hu.restrict (s := K)).aestronglyMeasurable)
    filter_upwards [hμ] with w hw
    change ‖kernel (z - w) * u w‖ ≤ _
    rw [norm_mul, norm_kernel]
    gcongr
    exact hsep (mem_ball_self (by positivity)) hw
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun x w => kernel (x - w) * u w)
    (F' := fun x w => derivativeKernel (x - w) * u w) hU
    (Eventually.of_forall fun x => (hk_meas x).aestronglyMeasurable.mul
      (hu.restrict (s := K)).aestronglyMeasurable) hint
    ((hd_meas z).aestronglyMeasurable.mul (hu.restrict (s := K)).aestronglyMeasurable)
    (hμ.mono fun w hw x hx => hbound x w hx hw)
    ((hu.restrict (s := K)).norm.const_mul _)
    (hμ.mono fun w hw x hx => (hasDerivAt_kernel_sub x w (by
      intro he
      have h := hsep hx hw
      rw [he, sub_self, norm_zero] at h
      linarith)).mul_const (u w))
  rw [funext (transform_eq_integralOn measurableSet_closedBall hK)]
  exact hd.2

private theorem dz_eq_deriv {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    planeDz f z = d := by
  have hD := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [planeDz, wirtingerZ, planePartial, hD]
  change (1 * d - Complex.I * (Complex.I * d)) / 2 = d
  linear_combination (-(d / 2)) * Complex.I_sq

/-- Away from a disk containing the input, the transform is complex differentiable
and both its value and its derivative satisfy inverse-power bounds. -/
theorem transform_exterior {u : ℂ → ℂ} (hui : Integrable u planeArea)
    (hc : HasCompactSupport u) :
    ∃ R > 0, ∃ C ≥ 0, ∀ z : ℂ, R < ‖z‖ →
      DifferentiableAt ℂ (transform u) z ∧
      ‖transform u z‖ ≤ C / ‖z‖ ∧ ‖planeDz (transform u) z‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨S, hS, hK⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  let K := closedBall (0 : ℂ) S
  let μ : Measure ℂ := volume.restrict K
  have hsupp : support u ⊆ K := (subset_tsupport u).trans (hK.trans ball_subset_closedBall)
  let M := ∫ w, ‖u w‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨4 * S, by positivity, 4 / Real.pi * M, by positivity, ?_⟩
  intro z hz
  have hz0 : 0 < ‖z‖ := by linarith
  have hsep (w : ℂ) (hw : w ∈ K) : ‖z‖ / 2 ≤ ‖z - w‖ := by
    have ht := norm_add_le (z - w) w
    rw [sub_add_cancel] at ht
    rw [show K = closedBall (0 : ℂ) S from rfl, mem_closedBall, dist_zero_right] at hw
    linarith
  have hmem : ∀ᵐ w ∂μ, w ∈ K := ae_restrict_mem measurableSet_closedBall
  have hn : Integrable (fun w => ‖u w‖) μ := (hui.restrict (s := K)).norm
  have hd := hasDerivAt_transform_outside hui hS hsupp hz
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [transform_eq_integralOn measurableSet_closedBall hsupp]
    calc
      _ ≤ ∫ w, (1 / (Real.pi * (‖z‖ / 2))) * ‖u w‖ ∂μ := by
        apply norm_integral_le_of_norm_le (hn.const_mul _)
        filter_upwards [hmem] with w hw
        rw [norm_mul, norm_kernel]
        gcongr
        exact hsep w hw
      _ ≤ _ := by
        rw [integral_const_mul]
        change 1 / (Real.pi * (‖z‖ / 2)) * M ≤ (4 / Real.pi * M) / ‖z‖
        apply (le_div_iff₀ hz0).2
        rw [show 1 / (Real.pi * (‖z‖ / 2)) * M * ‖z‖ = 2 / Real.pi * M by
          field_simp]
        gcongr
        norm_num
  · rw [dz_eq_deriv hd]
    calc
      _ ≤ ∫ w, (1 / (Real.pi * (‖z‖ / 2) ^ 2)) * ‖u w‖ ∂μ := by
        apply norm_integral_le_of_norm_le (hn.const_mul _)
        filter_upwards [hmem] with w hw
        rw [norm_mul, norm_derivativeKernel]
        gcongr
        exact hsep w hw
      _ = _ := by
        rw [integral_const_mul]
        change 1 / (Real.pi * (‖z‖ / 2) ^ 2) * M = (4 / Real.pi * M) / ‖z‖ ^ 2
        field_simp
        ring

theorem smooth_transform_decay : CauchyKernelSpec.smooth_transform_decay := by
  intro u hu hc
  have hui : Integrable u (volume : Measure ℂ) :=
    hu.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨R, hR, C, hC, h⟩ := transform_exterior hui hc
  exact ⟨R, hR, C, hC, fun z hz => (h z hz).2⟩

theorem smooth_transform_derivatives_L2 : CauchyKernelSpec.smooth_transform_derivatives_L2 := by
  intro u hu hc
  obtain ⟨hs, hd⟩ := smooth_transform u hu hc
  refine ⟨?_, ?_⟩
  · let f := planeDz (transform u)
    have hdf := (contDiffOne hs).continuous_fderiv (by decide)
    have hf : Continuous f := by
      unfold f planeDz wirtingerZ planePartial
      fun_prop
    change MemLp f 2 (volume : Measure ℂ)
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    obtain ⟨R, hR, C, hC, hdecay⟩ := smooth_transform_decay u hu hc
    let K := closedBall (0 : ℂ) (max R 1)
    have hinner : IntegrableOn (fun z => ‖f z‖ ^ 2) K volume :=
      (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hdim : (Module.finrank ℝ ℂ : ℝ) < 4 := by norm_num [Complex.finrank_real_complex]
    have hweight : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) volume := by
      simpa only [show -(4 : ℝ) / 2 = -2 by norm_num] using
        (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) hdim)
    have houter : IntegrableOn (fun z => ‖f z‖ ^ 2) Kᶜ volume := by
      apply ((hweight.const_mul (4 * C ^ 2)).restrict (s := Kᶜ)).mono'
        ((hf.norm.pow 2).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet.compl : MeasurableSet Kᶜ)]
        with z hz
      have hz' : max R 1 < ‖z‖ := by simpa [K, mem_closedBall, dist_zero_right] using hz
      have hzR := (le_max_left R 1).trans_lt hz'
      have hz1 := (le_max_right R 1).trans_lt hz'
      have hnz : 0 < ‖z‖ ^ 2 := by positivity
      have hnz' : 0 < 1 + ‖z‖ ^ 2 := by positivity
      change ‖‖f z‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg hnz'.le, Real.rpow_two]
      calc
        ‖f z‖ ^ 2 ≤ (C / ‖z‖ ^ 2) ^ 2 := by gcongr; exact (hdecay z hzR).2
        _ ≤ 4 * C ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
          rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hnz) (sq_pos_of_pos hnz')]
          have hh : (1 + ‖z‖ ^ 2) ^ 2 ≤ (2 * ‖z‖ ^ 2) ^ 2 := by
            gcongr
            nlinarith
          calc
            C ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 ≤ C ^ 2 * (2 * ‖z‖ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hh (sq_nonneg _)
            _ = 4 * C ^ 2 * (‖z‖ ^ 2) ^ 2 := by ring
    exact integrableOn_univ.mp (by simpa only [union_compl_self] using hinner.union houter)
  · rw [hd]
    change MemLp u 2 (volume : Measure ℂ)
    exact hu.continuous.memLp_of_hasCompactSupport hc

end YeChenII.CauchyKernel
