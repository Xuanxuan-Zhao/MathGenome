import Mathlib.Analysis.Convex.PathConnected
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_KUMMER_SHIFTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EulerGaussIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerSeries
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter Set Metric MeasureTheory Topology
namespace JointExpansions.AN14
open private germ_eq m_jet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerSeries
open private op_deriv op_shift from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussSeries

private lemma nextAllowed {b : ℂ} (h : allowed b) : allowed (b+1) := by
  intro n e
  apply h (n+1)
  push_cast
  linear_combination e

private lemma domainZero : (0:ℂ) ∈ gaussDomain :=
  EulerIntegral.disk (mem_ball_self zero_lt_one)

private lemma domainConnected : IsPreconnected gaussDomain := by
  have h : StarConvex ℝ (0:ℂ) gaussDomain := by
    intro z hz a b ha hb hab
    simpa [Complex.real_smul, Slit.ray] using Slit.radial hz ⟨b,hb,by linarith⟩
  exact (h.isPathConnected domainZero).isConnected.isPreconnected

private lemma gRec {a b c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (ho : gaussOperator a b c f =ᶠ[𝓝 0] fun _ => 0) (n : ℕ) :
    (n+c) * iteratedDeriv (n+1) f 0 = (n+a)*(n+b)*iteratedDeriv n f 0 := by
  rw [← sub_eq_zero, ← op_deriv _ _ _ hf, ho.iteratedDeriv_eq n]
  simp

private lemma gODE (a b c : ℂ) (hc : allowed c) :
    gaussOperator a b c (gaussF a b c) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  exact (gaussF_solution a b c hc z (EulerIntegral.disk hz)).2

theorem gaussF_shift : Specs.gaussF_shift := by
  intro a b c hc z hz
  have hd := nextAllowed hc
  have hf : AnalyticOnNhd ℂ (gaussF a b c) gaussDomain :=
    fun w hw => (gaussF_solution a b c hc w hw).1
  have hg : AnalyticOnNhd ℂ (gaussF (a+1) (b+1) (c+1)) gaussDomain :=
    fun w hw => (gaussF_solution _ _ _ hd w hw).1
  have h := hf 0 domainZero
  have k := hg 0 domainZero
  have he : gaussOperator (a+1) (b+1) (c+1) (deriv (gaussF a b c)) =ᶠ[𝓝 0] fun _ => 0 :=
    (op_shift a b c h).symm.trans ((gODE a b c hc).deriv.trans (by simp))
  have ha : AnalyticOnNhd ℂ (fun w => a*b/c * gaussF (a+1) (b+1) (c+1) w) gaussDomain :=
    fun w hw => analyticAt_const.mul (hg w hw)
  convert (hf z hz).differentiableAt.hasDerivAt using 1
  symm
  apply hf.deriv.eqOn_of_preconnected_of_eventuallyEq ha domainConnected domainZero _ hz
  apply germ_eq h.deriv (ha _ domainZero)
  intro n
  rw [iteratedDeriv_const_mul_field]
  induction n with
  | zero =>
    have hh := (gODE a b c hc).eq_of_nhds
    simp [gaussOperator, (gaussF_origin a b c hc).1] at hh
    have hn : c ≠ 0 := by simpa using hc 0
    simp [(gaussF_origin (a+1) (b+1) (c+1) hd).1]
    field_simp
    linear_combination hh
  | succ n ih =>
    have hn : (n:ℂ)+(c+1) ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left (hd n)
    apply mul_left_cancel₀ hn
    rw [gRec h.deriv he, mul_left_comm _ (a*b/c), gRec k (gODE _ _ _ hd), ih]
    ring

theorem kummerM_shift : Specs.kummerM_shift := by
  intro a b hb z
  have hd := nextAllowed hb
  have hf := (kummer_solution a b hb).1
  have hg := (kummer_solution (a+1) (b+1) hd).1
  have h : AnalyticOnNhd ℂ (deriv (kummerM a b)) univ := fun w _ => (hf.analyticAt w).deriv
  have k : AnalyticOnNhd ℂ (fun w => a/b * kummerM (a+1) (b+1) w) univ :=
    fun w _ => analyticAt_const.mul (hg.analyticAt w)
  convert (hf z).hasDerivAt using 1
  symm
  apply congrFun (h.eq_of_eventuallyEq k (z₀ := 0) _) z
  apply germ_eq (h _ trivial) (k _ trivial)
  intro n
  rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', m_jet a b hb, m_jet _ _ hd]
  simp [rising, ascPochhammer_succ_left, Polynomial.eval_comp, mul_div_mul_comm]

theorem kummerM_transform : Specs.kummerM_transform := by
  intro a b hb z
  let g := kummerM (b-a) b
  let y := fun w : ℂ => exp w * g (-w)
  have hg : Differentiable ℂ g := (kummer_solution (b-a) b hb).1
  have dg (w : ℂ) := (hg (-w)).hasDerivAt.comp w (hasDerivAt_id' w).neg
  have dy (w : ℂ) : HasDerivAt y (exp w * (g (-w) - deriv g (-w))) w := by
    convert (Complex.hasDerivAt_exp w).mul (dg w) using 1
    · rfl
    simp [Function.comp_def]
    ring
  have hy : Differentiable ℂ y := fun w => (dy w).differentiableAt
  have eq : ∀ w, kummerOperator a b y w = 0 := by
    intro w
    have dd := (hg.analyticAt (-w)).deriv.differentiableAt.hasDerivAt.comp w (hasDerivAt_id' w).neg
    have hh := (Complex.hasDerivAt_exp w).mul ((dg w).sub dd)
    have e : deriv y = exp * (g ∘ Neg.neg - deriv g ∘ Neg.neg) :=
      funext fun x => (dy x).deriv
    have ho : kummerOperator (b-a) b g (-w) = 0 := (kummer_solution _ _ hb).2.2 _
    unfold kummerOperator at *
    rw [e, hh.deriv]
    simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, y]
    linear_combination -exp w * ho
  have he := kummer_unique a b hb y (hy.analyticAt 0)
    (by simp [y,g,(kummer_solution (b-a) b hb).2.1]) (Eventually.of_forall eq)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (show AnalyticOnNhd ℂ y univ from fun w _ => hy.analyticAt w)
    (fun w _ => (kummer_solution a b hb).1.analyticAt w) he) z |>.symm

private def kernel (R : ℝ) (w : ℂ) := exp (log (1-w/R) * (-R : ℂ))

private lemma kernel_limit : TendstoLocallyUniformly kernel exp atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro w
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 w
  have hw : Tendsto (fun p : ℝ × ℂ => p.2) l (𝓝 w) := tendsto_snd
  have hr : Tendsto (fun p : ℝ × ℂ => p.1) l atTop := tendsto_fst
  have hi : Tendsto (fun p : ℝ × ℂ => (p.1 : ℂ)⁻¹) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hr)
  have hu : Tendsto (fun p : ℝ × ℂ => 1 - p.2/p.1) l (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℂ))).sub (hw.mul hi)
  have hd := Complex.hasDerivAt_log (show (1:ℂ) ∈ slitPlane from one_mem_slitPlane)
  have hs : Tendsto (fun p : ℝ × ℂ => dslope log 1 (1-p.2/p.1)) l (𝓝 1) := by
    simpa [Function.comp_def, dslope_same, hd.deriv] using
      (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hu
  have hk : Tendsto (fun p : ℝ × ℂ => kernel p.1 p.2) l (𝓝 (exp w)) := by
    have he := (continuous_exp.tendsto (w*1)).comp (hw.mul hs)
    rw [mul_one] at he
    apply he.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with p hp
    simp only [Function.comp_apply, kernel]
    congr 1
    by_cases h : p.2 = 0
    · simp [h]
    have hn : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    rw [dslope_of_ne _ (by simpa using div_ne_zero h hn : 1-p.2/p.1 ≠ (1:ℂ)),
      slope_def_field, log_one, sub_zero, sub_right_comm, sub_self, zero_sub]
    field_simp
  exact (((continuous_exp.tendsto w).comp hw).prodMk_nhds hk).mono_right (nhds_le_uniformity _)


open EulerIntegral

private lemma gaussSwap (a b c z : ℂ) (hc : allowed c) (hz : ‖z‖ < 1) :
    gaussF a b c z = gaussF b a c z := by
  apply (gaussF_disk a b c z hc hz).unique
  simpa only [gaussCoeff, mul_comm (rising b _) (rising a _)] using gaussF_disk b a c z hc hz

theorem gaussF_confluence : Specs.gaussF_confluence := by
  intro a c ha hc S hS
  let C := Gamma c / (Gamma a * Gamma (c-a))
  let u := W a (c-a)
  have hu : Integrable u μ := iw ha (show 0 < (c-a).re from sub_pos.mpr hc)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let T := (fun p : ℂ × ℝ => p.1 * p.2) '' (S ×ˢ Icc (0:ℝ) 1)
  have hT : IsCompact T := (hS.prod isCompact_Icc).image (by fun_prop)
  have hk := tendstoLocallyUniformly_iff_forall_isCompact.mp kernel_limit T hT
  rw [Metric.tendstoUniformlyOn_iff] at hk ⊢
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hε (‖C‖ * ∫ t, ‖u t‖ ∂μ)
  filter_upwards [eventually_gt_atTop B, eventually_gt_atTop 0, hk δ hδ] with R hR hr h
  intro z hz
  have hz' : ‖z/(R:ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact (hB z hz).trans_lt hR
  have hs : z/(R:ℂ) ∈ gaussDomain := disk (by simpa using hz')
  obtain ⟨hi,he⟩ := gaussF_euler R a c ha hc _ hs
  obtain ⟨hj,hf⟩ := kummer_euler a c z ha hc
  rw [gaussSwap _ _ _ _ (posAllowed (ha.trans hc)) hz', he, hf,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, dist_eq_norm_sub,
    ← mul_sub, norm_mul, ← integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hj)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi)]
  apply lt_of_le_of_lt _ hd
  rw [mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (hu.norm.mul_const δ)
  filter_upwards [aeT] with t ht
  have hm := h (z*t) ⟨(z,t),⟨hz,Ioo_subset_Icc_self ht⟩,rfl⟩
  rw [dist_eq_norm_sub, kernel] at hm
  change ‖exp (z*t) * u t - u t * (1-z/(R:ℂ)*t)^(-(R:ℂ))‖ ≤ ‖u t‖ * δ
  rw [mul_comm _ (u t), ← mul_sub, norm_mul,
    cpow_def_of_ne_zero (slitPlane_ne_zero (slit hs (Ioo_subset_Icc_self ht))),
    div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)

end JointExpansions.AN14
