import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.CircleIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set Complex Filter
open scoped ContDiff Real Convolution Topology
namespace FourVolumes.AN05.CauchyTransform
abbrev cauchyKernel := FourVolumes.AN05.cauchyKernel
abbrev cauchyTransform := FourVolumes.AN05.cauchyTransform

theorem kernelLocal : Expected.kernelLocal := by
  unfold Expected.kernelLocal
  apply locallyIntegrable_of_norm_le_rpow (C := ‖(π : ℂ)‖⁻¹) (α := 1)
  · norm_num [Complex.finrank_real_complex]
  · filter_upwards with w
    simp [FourVolumes.AN05.cauchyKernel, Real.rpow_neg, mul_comm]
  · unfold FourVolumes.AN05.cauchyKernel
    exact (by fun_prop : Measurable (fun w : ℂ => 1 / ((π : ℂ) * w))).aestronglyMeasurable
  · norm_num [Complex.finrank_real_complex]

private abbrev L := ContinuousLinearMap.mul ℝ ℂ

private theorem conv (a : ℂ → ℂ) :
    cauchyTransform a = (cauchyKernel ⋆[L, volume] a) := by
  funext z
  rw [convolution_def, ← integral_sub_left_eq_self (fun w => L (cauchyKernel w) (a (z-w))) volume z]
  unfold cauchyTransform FourVolumes.AN05.cauchyTransform
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp [L, cauchyKernel, FourVolumes.AN05.cauchyKernel, div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem localK : LocallyIntegrable cauchyKernel volume := kernelLocal

private theorem evalConv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E →L[ℝ] ℂ) (hg : HasCompactSupport g) (hc : Continuous g) (z : ℂ) (v : E) :
    ((cauchyKernel ⋆[L.precompR E, volume] g) z) v = cauchyTransform (fun w => g w v) z := by
  rw [conv, convolution_def, convolution_def, ContinuousLinearMap.integral_apply
    (hg.convolutionExists_right (L.precompR E) localK hc z)]
  rfl

theorem transformParameters : Expected.transformParameters := by
  intro P _ _ _ s a hs ha hloc
  dsimp only
  simp_rw [conv]
  constructor
  · intro q hq
    obtain ⟨U, hu, hp, sub, K, hk, h⟩ := hloc q.1 hq.1
    have H := contDiffOn_convolution_right_with_param L hu hk h localK
      (ha.mono (prod_mono sub (Subset.refl _)))
    exact (H.contDiffAt ((hu.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).contDiffWithinAt
  · intro q hq v
    obtain ⟨U, hu, hp, sub, K, hk, h⟩ := hloc q.1 hq
    have H := hasFDerivAt_convolution_right_with_param L hu hk h localK
      ((ha.mono (prod_mono sub (Subset.refl _))).of_le (by simp)) q hp
    rw [H.fderiv, ← conv]
    apply evalConv
    · apply HasCompactSupport.intro hk
      intro x hx
      refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
      filter_upwards [ (hu.prod hk.isClosed.isOpen_compl).mem_nhds
        (show (q.1,x) ∈ U ×ˢ Kᶜ from ⟨hp,hx⟩)] with y hy using h _ _ hy.1 hy.2
    · exact (ha.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) (by simp)).comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => ⟨hq,trivial⟩)

private def unitDir (t : ℝ) := exp (t * I)
private def radial (φ : ℂ → ℂ) (p : ℝ × ℝ) :=
  fderiv ℝ φ (circleMap 0 p.1 p.2) (unitDir p.2)
private def angular (φ : ℂ → ℂ) (r t : ℝ) :=
  fderiv ℝ φ (circleMap 0 r t) (circleMap 0 r t * I)
private def density (φ : ℂ → ℂ) (p : ℝ × ℝ) :=
  planeDbar φ (circleMap 0 p.1 p.2) / ((π : ℂ) * unitDir p.2)

private lemma decomp (D : ℂ →L[ℝ] ℂ) (u : ℂ) :
    u * (D u + I * D (u * I)) = (u.re ^ 2 + u.im ^ 2 : ℂ) * (D 1 + I * D I) := by
  have A : D u = (u.re : ℂ) * D 1 + (u.im : ℂ) * D I := by
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul]
  have B : D (u * I) = -(u.im : ℂ) * D 1 + (u.re : ℂ) * D I := by
    rw [← ofReal_neg, ← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [A, B]
  conv => lhs; arg 1; rw [← re_add_im u]
  linear_combination ((u.im : ℂ) * u.re * D I - (u.im : ℂ)^2 * D 1) * I_sq

private lemma splitDensity (φ : ℂ → ℂ) (r t : ℝ) (hr : 0 < r) :
    density φ (r,t) = (1 / (2 * (π : ℂ))) *
      (radial φ (r,t) + (I / r) * angular φ r t) := by
  let D := fderiv ℝ φ (circleMap 0 r t)
  have h := decomp D (unitDir t)
  have h1 : ((unitDir t).re : ℂ)^2 + ((unitDir t).im : ℂ)^2 = 1 := by
    simp only [unitDir, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [h1, one_mul] at h
  have h2 : circleMap 0 r t * I = r • (unitDir t * I) := by
    simp [circleMap, unitDir, Complex.real_smul, mul_assoc]
  change ((D 1 + I * D I) / 2) / ((π : ℂ) * unitDir t) =
    _ * (D (unitDir t) + (I / r) * D (circleMap 0 r t * I))
  rw [← h, h2, map_smul, Complex.real_smul]
  have hu : unitDir t ≠ 0 := exp_ne_zero _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

variable {φ : ℂ → ℂ}

private lemma radialCont (h : ContDiff ℝ ∞ φ) : Continuous (radial φ) := by
  have := h.continuous_fderiv (by simp)
  unfold radial unitDir circleMap
  fun_prop

private lemma densityCont (h : ContDiff ℝ ∞ φ) : Continuous (density φ) := by
  have := h.continuous_fderiv (by simp)
  unfold density planeDbar unitDir circleMap
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (exp_ne_zero _)

private lemma angularCont (h : ContDiff ℝ ∞ φ) (r : ℝ) : Continuous (angular φ r) := by
  have := h.continuous_fderiv (by simp)
  unfold angular circleMap
  fun_prop

private lemma angleIntegral (h : ContDiff ℝ ∞ φ) (r : ℝ) :
    ∫ t in Ioo (-π) π, angular φ r t = 0 := by
  have H : ∀ t ∈ uIcc (-π) π, HasDerivAt (φ ∘ circleMap 0 r) (angular φ r t) t :=
    fun t _ => (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_circleMap 0 r t)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (show -π ≤ π by linarith [Real.pi_pos]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt H ((angularCont h r).intervalIntegrable _ _)]
  simp [circleMap, exp_pi_mul_I, exp_neg_pi_mul_I]

private lemma densityIntegral (h : ContDiff ℝ ∞ φ) (r : ℝ) (hr : 0 < r) :
    ∫ t in Ioo (-π) π, density φ (r,t) =
      (1 / (2 * (π : ℂ))) * ∫ t in Ioo (-π) π, radial φ (r,t) := by
  simp_rw [fun t => splitDensity φ r t hr]
  have hc : Continuous (fun t => radial φ (r,t)) :=
    (radialCont h).comp (continuous_const.prodMk continuous_id)
  rw [integral_const_mul, integral_add (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (((angularCont h r).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _),
    integral_const_mul, angleIntegral h, mul_zero, add_zero]

private lemma radialIntegral (h : ContDiff ℝ ∞ φ) (R t : ℝ) (hR : 0 < R)
    (hz : φ (circleMap 0 R t) = 0) :
    ∫ r in Ioc 0 R, radial φ (r,t) = -φ 0 := by
  have hc : Continuous (fun r => radial φ (r,t)) :=
    (radialCont h).comp (continuous_id.prodMk continuous_const)
  have H : ∀ r ∈ uIcc 0 R, HasDerivAt (φ ∘ fun x => circleMap 0 x t) (radial φ (r,t)) r := by
    intro r _
    refine (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ?_
    simpa [circleMap, unitDir] using (ofRealCLM.hasDerivAt (x := r)).mul_const (exp (t * I))
  rw [← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt H (hc.intervalIntegrable _ _)]
  simp [hz]

private lemma polar (φ : ℂ → ℂ) :
    (∫ w, cauchyKernel w * planeDbar φ w) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, density φ p := by
  rw [← Complex.integral_comp_polarCoord_symm]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨r,t⟩ hp
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (show 0 < r from hp.1).ne'
  have h : Complex.polarCoord.symm (r,t) = circleMap 0 r t := by
    simp [Complex.polarCoord_symm_apply, circleMap, exp_mul_I]
  dsimp only
  rw [h, Complex.real_smul]
  simp only [density, cauchyKernel, FourVolumes.AN05.cauchyKernel, circleMap, zero_add, unitDir]
  field_simp

private lemma rectInt {f : ℝ × ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Ioc 0 R ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

private lemma rect (h : ContDiff ℝ ∞ φ) (R : ℝ) (hr : 0 < R)
    (hz : ∀ t, φ (circleMap 0 R t) = 0) :
    (∫ p in Ioc 0 R ×ˢ Ioo (-π) π, density φ p) = -φ 0 := by
  rw [(show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl), setIntegral_prod _ (rectInt (densityCont h) R)]
  have H : (∫ r in Ioc 0 R, ∫ t in Ioo (-π) π, density φ (r,t)) =
      (1 / (2 * (π : ℂ))) * ∫ p in Ioc 0 R ×ˢ Ioo (-π) π, radial φ p
        ∂(volume : Measure ℝ).prod volume := by
    rw [setIntegral_prod _ (rectInt (radialCont h) R), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr' => densityIntegral h r hr'.1
  have hi := rectInt (radialCont h) R
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  rw [H, ← Measure.prod_restrict, integral_prod_symm _ hi]
  simp_rw [fun t => radialIntegral h R t hr (hz t)]
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos]),
    Complex.real_smul]
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem kernelDelta : Expected.kernelDelta := by
  intro φ h hc
  obtain ⟨R, hr, hb⟩ := (hc.isCompact.union (hc.fderiv ℝ).isCompact).isBounded.exists_pos_norm_lt
  have hz : ∀ t, φ (circleMap 0 R t) = 0 := by
    intro t
    by_contra hn
    have H := hb _ (Or.inl (subset_tsupport φ hn))
    simp [abs_of_pos hr] at H
  rw [polar, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (prod_mono (show Ioc 0 R ⊆ Ioi 0 from fun _ hx => hx.1) (Subset.refl _)) ?_,
    rect h R hr hz, neg_neg]
  rintro ⟨r,t⟩ hp
  have hD : fderiv ℝ φ (circleMap 0 r t) = 0 := by
    by_contra hn
    have H := hb _ (Or.inr (subset_tsupport (fderiv ℝ φ) hn))
    exact hp.2 ⟨⟨hp.1.1, (le_abs_self r).trans (by simpa using H.le)⟩,hp.1.2⟩
  simp [density, planeDbar, hD]

private lemma inverse (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : ℂ) :
    cauchyTransform (planeDbar φ) z = φ z := by
  let ψ := fun x => φ (z - x)
  have hd : ∀ x, planeDbar ψ x = -planeDbar φ (z-x) := by
    intro x
    have H := (h.differentiable (by simp) (z-x)).hasFDerivAt.comp x
      ((hasFDerivAt_const z x (𝕜 := ℝ)).sub (hasFDerivAt_id x))
    unfold planeDbar
    change (fderiv ℝ (φ ∘ fun w => z - w) x 1 + I * fderiv ℝ (φ ∘ fun w => z - w) x I) / 2 = _
    rw [H.fderiv]
    simp
    ring
  have H := kernelDelta ψ (h.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft z))
  simp_rw [hd, mul_neg] at H
  rw [integral_neg, neg_neg, show ψ 0 = φ z by simp [ψ]] at H
  rw [conv]
  exact H

theorem transformSolution : Expected.transformSolution := by
  intro a h hc
  have deriv : ∀ z v : ℂ, fderiv ℝ (cauchyTransform a) z v =
      cauchyTransform (fun w => fderiv ℝ a w v) z := by
    intro z v
    rw [conv, (hc.hasFDerivAt_convolution_right L localK (h.of_le (by simp)) z).fderiv]
    exact evalConv _ (hc.fderiv ℝ) (h.continuous_fderiv (by simp)) z v
  refine ⟨?_, ?_, funext (inverse h hc), deriv⟩
  · change ContDiff ℝ ∞ (cauchyTransform a)
    rw [conv]
    exact hc.contDiff_convolution_right L localK h
  · funext z
    have hi : ∀ v : ℂ, Integrable (fun w => cauchyKernel w * fderiv ℝ a (z-w) v) volume :=
      fun v => Integrable.apply_continuousLinearMap
        ((hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) localK
          (h.continuous_fderiv (by simp)) z) v
    rw [← inverse h hc z]
    unfold planeDbar
    rw [deriv, deriv]
    simp_rw [conv, convolution_def]
    change ((∫ w, cauchyKernel w * fderiv ℝ a (z-w) 1) +
      I * (∫ w, cauchyKernel w * fderiv ℝ a (z-w) I)) / 2 =
        ∫ w, cauchyKernel w * ((fderiv ℝ a (z-w) 1 + I * fderiv ℝ a (z-w) I) / 2)
    rw [← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul I),
      ← integral_div]
    apply integral_congr_ae
    filter_upwards with w
    ring

end FourVolumes.AN05.CauchyTransform
