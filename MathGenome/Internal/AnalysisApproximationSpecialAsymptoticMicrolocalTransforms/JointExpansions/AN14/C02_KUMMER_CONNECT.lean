import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_KUMMER_CONNECT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerRight
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Complex Filter Topology Set Metric
open scoped Real
namespace JointExpansions.AN14
noncomputable section
open private clearConn duParam extendEq allowInt nonintTwo from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerRight

private lemma slopeEntire {f : ℂ → ℂ} (h : Differentiable ℂ f) (n : ℂ) :
    Differentiable ℂ (dslope f n) :=
  differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr h.differentiableOn)

private lemma slopeBound {f : ℂ → ℂ} (h : Differentiable ℂ f) {n : ℂ} {C : ℝ}
    (hc : ∀ w ∈ closedBall n 1, ‖f w‖ ≤ C) :
    ∀ w ∈ closedBall n 1, ‖dslope f n w‖ ≤ C + C := by
  intro w hw
  apply norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := n) (r := 1))
    (slopeEntire h n).diffContOnCl _ (by rwa [closure_ball n one_ne_zero])
  rw [frontier_ball n one_ne_zero]
  intro v hv
  have he := mem_sphere_iff_norm.mp hv
  rw [dslope_of_ne _ (ne_of_mem_sphere hv one_ne_zero), slope_def_field, norm_div, he, div_one]
  exact (norm_sub_le _ _).trans (add_le_add (hc v (sphere_subset_closedBall hv))
    (hc n (mem_closedBall_self zero_le_one)))

-- Uniform convergence of the difference quotients on compact subsets of the slit.
private lemma partialHolomorphic (F : ℂ → ℂ → ℂ)
    (hc : ContinuousOn (Function.uncurry F) (slitPlane ×ˢ univ))
    (hb : ∀ z ∈ slitPlane, Differentiable ℂ (F z))
    (hz : ∀ b, DifferentiableOn ℂ (fun z => F z b) slitPlane) (n : ℂ) :
    DifferentiableOn ℂ (fun z => deriv (F z) n) slitPlane := by
  let Q := fun w z => dslope (F z) n w
  have hu : TendstoLocallyUniformlyOn Q (fun z => deriv (F z) n) (𝓝[≠] n) slitPlane := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitPlane]
    intro K hK hk
    obtain ⟨C,hC⟩ := (hk.prod (isCompact_closedBall n 1)).exists_bound_of_continuousOn
      (hc.mono (prod_mono hK (subset_univ _)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have ht : Tendsto (fun w : ℂ => ‖w-n‖ * (C+C+(C+C))) (𝓝 n) (𝓝 0) := by
      simpa using! ((continuousAt_id.sub (continuousAt_const (y := n))).norm.mul
        (continuousAt_const (y := C+C+(C+C)))).tendsto (x := n)
    filter_upwards [(ht.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds n zero_lt_one)] with w hw hw' z h
    have d := hb z (hK h)
    have h1 := slopeBound (n := n) (C := C) d (fun v hv => hC (z,v) ⟨h,hv⟩)
    have h2 := slopeBound (slopeEntire d n) h1 w (ball_subset_closedBall hw')
    rw [dist_comm, dist_eq_norm, show deriv (F z) n = dslope (F z) n n from
      (dslope_same _ _).symm]
    unfold Q
    rw [← sub_smul_dslope, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hw
  apply hu.differentiableOn _ isOpen_slitPlane
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ n := hw
  simp only [Q, dslope_of_ne _ hw', slope_def_field]
  exact ((hz w).sub (hz n)).div_const _

private def denom (b : ℂ) := sin (b * π) / π

private lemma piNZ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma denomDeriv (b : ℂ) : HasDerivAt denom (cos (b * π)) b := by
  simpa [denom] using! (((hasDerivAt_id' b).mul_const (π : ℂ)).csin.div_const (π : ℂ))

private lemma denomEntire : Differentiable ℂ denom := fun b => (denomDeriv b).differentiableAt

private lemma denomNZ {b : ℂ} : denom b ≠ 0 ↔ ∀ n : ℤ, b ≠ n := by
  simp [denom, div_eq_zero_iff, Complex.sin_eq_zero_iff, mul_left_inj' piNZ]

private lemma simpleZero {b : ℂ} (h : denom b = 0) : deriv denom b ≠ 0 := by
  rw [(denomDeriv b).deriv]
  have hs : sin (b * π) = 0 := (div_eq_zero_iff.mp h).resolve_right piNZ
  rcases Complex.sin_eq_zero_iff_cos_eq.mp hs with e|e <;> simp [e]

private def numer (a z b : ℂ) :=
  regularizedKummerM a b z * (Gamma (1+a-b))⁻¹ -
    z^(1-b) * regularizedKummerM (1+a-b) (2-b) z * (Gamma a)⁻¹

private lemma numerDiff (a : ℂ) {z b : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (Function.uncurry (numer a)) (z,b) := by
  have d1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (a,p.2,p.1)) (z,b) := by fun_prop
  have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (1+a-p.2,2-p.2,p.1)) (z,b) := by fun_prop
  have d3 : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1+a-p.2) (z,b) := by fun_prop
  have dp : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 ^ (1-p.2)) (z,b) :=
    differentiableAt_fst.cpow (by fun_prop) hz
  exact ((kummer_regularized_entire.differentiableAt.comp _ d1).mul
    (Gamma_reciprocal.2.1.differentiableAt.comp _ d3)).sub
    ((dp.mul (kummer_regularized_entire.differentiableAt.comp _ d2)).mul_const _)

private lemma numerB (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (numer a z) := fun b =>
  (numerDiff a (b := b) hz).comp (f := fun w => (z,w)) b (by fun_prop)

private lemma numerZ (a b : ℂ) :
    DifferentiableOn ℂ (fun z => numer a z b) slitPlane := fun z hz =>
  ((numerDiff a (b := b) hz).comp (f := fun w => (w,b)) z (by fun_prop)).differentiableWithinAt

private lemma rightNhd : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
  continuous_re.continuousAt (lt_mem_nhds (by simp : 0 < (1:ℂ).re))

private lemma slitIdentity {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hg : DifferentiableOn ℂ g slitPlane) (he : ∀ z : ℂ, 0 < z.re → f z = g z) :
    EqOn f g slitPlane :=
  (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane (rightNhd.mono he)

private lemma numerRight {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    numer a z = fun b => tricomiU a b z * denom b := by
  funext b
  have h : denom (1/2) ≠ 0 := by
    rw [denom, div_mul_eq_mul_div, one_mul, Complex.sin_pi_div_two]
    exact div_ne_zero one_ne_zero piNZ
  refine extendEq (x := 1/2) (numerB a (.inl hz)) ((duParam ha hz).mul denomEntire) ?_ b
  filter_upwards [(denomEntire.continuous.continuousAt.eventually_ne h)] with w hw
  have hw' := denomNZ.mp hw
  have e : denom w = (Gamma w)⁻¹ * (Gamma (1-w))⁻¹ := by
    rw [← mul_inv, Gamma_mul_Gamma_one_sub, inv_div, mul_comm (π:ℂ)]
    rfl
  change numer a z w = tricomiU a w z * denom w
  rw [e, ← mul_assoc]
  exact ((clearConn hw').mpr (kummer_connection_right a w z ha hw' hz)).symm

private lemma vanish {a b z : ℂ} (ha : 0 < a.re) (hb : denom b = 0) (hz : z ∈ slitPlane) :
    numer a z b = 0 := by
  refine slitIdentity (numerZ a b) (differentiableOn_const (c := (0:ℂ))) ?_ hz
  intro w hw
  simp [numerRight ha hw, hb]

private def continued (a b z : ℂ) :=
  if denom b = 0 then deriv (numer a z) b / deriv denom b else numer a z b / denom b

private lemma continuedRight {a z : ℂ} (ha : 0 < a.re) (b : ℂ) (hz : 0 < z.re) :
    continued a b z = tricomiU a b z := by
  unfold continued
  rw [numerRight ha hz]
  split_ifs with h
  · rw [deriv_fun_mul (duParam ha hz b) (denomEntire b), h, mul_zero, zero_add,
      mul_div_cancel_right₀ _ (simpleZero h)]
  · exact mul_div_cancel_right₀ _ h

private lemma continuedZ (a b : ℂ) : DifferentiableOn ℂ (continued a b) slitPlane := by
  by_cases h : denom b = 0
  · unfold continued
    simp only [h, ↓reduceIte]
    exact (partialHolomorphic (numer a)
      (fun p hp => (numerDiff a (b := p.2) hp.1).continuousAt.continuousWithinAt)
      (fun _ hz => numerB a hz) (numerZ a) b).div_const _
  · unfold continued
    simp only [h, ↓reduceIte]
    exact (numerZ a b).div_const _

private lemma away {b : ℂ} (h : denom b = 0) :
    ∀ᶠ w in 𝓝[≠] b, denom w ≠ 0 :=
  (denomEntire b).hasDerivAt.eventually_ne (simpleZero h)

private lemma continuedB {a z : ℂ} (ha : 0 < a.re) (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun b => continued a b z) := by
  intro b
  have d := numerB a hz
  by_cases h : denom b = 0
  · have h' : dslope denom b b ≠ 0 := by rw [dslope_same]; exact simpleZero h
    apply ((slopeEntire d b b).div (slopeEntire denomEntire b b) h').congr_of_eventuallyEq
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{w | w ≠ b → denom w ≠ 0}, ?_, ?_⟩
    · exact eventually_nhdsWithin_iff.mp (away h)
    intro w hw
    by_cases e : w = b
    · subst w
      simp [continued,h]
    have hn := hw e
    simp only [continued, hn, ↓reduceIte, Pi.div_apply, dslope_of_ne _ e, slope_def_field,
      vanish ha h hz, h, sub_zero]
    field_simp [sub_ne_zero.mpr e]
  · apply ((d b).div (denomEntire b) h).congr_of_eventuallyEq
    filter_upwards [denomEntire.continuous.continuousAt.eventually_ne h] with w hw
    simp [continued, hw]

private lemma powerZ (c : ℂ) : DifferentiableOn ℂ (fun z : ℂ => z^c) slitPlane :=
  fun _ hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt

private lemma continuedSum {a b : ℂ} (ha : 0 < a.re) (hb : ∀ n : ℤ, b ≠ n) :
    EqOn (continued a b) (kummerConnectionSum a b) slitPlane := by
  apply slitIdentity (continuedZ a b)
  · have dm := (kummer_solution a b (allowInt hb)).1
    have dn := (kummer_solution (1+a-b) (2-b) (allowInt (nonintTwo hb))).1
    exact (dm.differentiableOn.const_mul _).add
      (((powerZ (1-b)).const_mul _).mul dn.differentiableOn)
  · intro z hz
    rw [continuedRight ha b hz]
    exact kummer_connection_right a b z ha hb hz

private lemma continuedW {a b : ℂ} (ha : 0 < a.re) (hb : ∀ n : ℤ, b ≠ n) :
    EqOn (wronskian (kummerM a b) (continued a b))
      (fun z => -Gamma b * exp z * z ^ (-b) / Gamma a) slitPlane := by
  have dm := (kummer_solution a b (allowInt hb)).1
  have du := continuedZ a b
  apply slitIdentity
  · exact (dm.differentiableOn.mul (du.deriv isOpen_slitPlane)).sub
      (dm.deriv.differentiableOn.mul du)
  · exact ((differentiable_exp.differentiableOn.const_mul _).mul (powerZ (-b))).div_const _
  · intro z hz
    have e : continued a b =ᶠ[𝓝 z] tricomiU a b := by
      filter_upwards [continuous_re.continuousAt (lt_mem_nhds hz)] with w hw
      exact continuedRight ha b hw
    rw [wronskian, e.deriv_eq, e.eq_of_nhds]
    exact kummer_wronskian_right a b z ha hb hz

theorem kummer_connection_slit : Specs.kummer_connection_slit := by
  refine ⟨kummer_connection_right, kummer_wronskian_right, ?_⟩
  intro a ha
  refine ⟨continued a, fun b _ hz => continuedRight ha b hz,
    fun b => (continuedZ a b).analyticOnNhd isOpen_slitPlane,
    fun _ hz => continuedB ha hz, ?_, fun _ hb _ hz =>
      ⟨continuedSum ha hb hz, continuedW ha hb hz⟩⟩
  intro n z hz
  have h : denom n = 0 := by rw [denom, Complex.sin_int_mul_pi, zero_div]
  apply (((continuedB ha hz).continuous.tendsto (n:ℂ)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [away h] with w hw
  exact continuedSum ha (denomNZ.mp hw) hz

end
end JointExpansions.AN14
