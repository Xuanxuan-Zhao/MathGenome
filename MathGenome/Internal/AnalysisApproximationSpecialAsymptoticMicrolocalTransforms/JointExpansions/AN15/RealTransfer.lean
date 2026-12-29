import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RealTransfer
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_NONSTATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicExpansion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Topology Set MeasureTheory Complex
open scoped ContDiff
open Specs.JointExpansions.AN15.Division Specs.JointExpansions.AN15.Transfer
open Specs.JointExpansions.AN15 (realCubicPhase airyPair)
noncomputable section
namespace JointExpansions.AN15.RealTransfer
open Transport

private abbrev ev (x : Space 1) := x 0

private lemma pd (f : ℝ → ℂ) (i : Fin 1) :
    partialD i (f ∘ ev) = deriv f ∘ ev := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  funext x
  unfold partialD
  by_cases h : DifferentiableAt ℝ f (ev x)
  · rw [fderiv_comp x h (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt,
      (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    change fderiv ℝ f (ev x) ((Pi.single (0 : Fin 1) 1 : Space 1) 0) = fderiv ℝ f (ev x) 1
    rw [Pi.single_eq_same]
  have hn : ¬ DifferentiableAt ℝ (f ∘ ev) x := by
    intro d
    have e : (fun _ : Fin 1 => ev x) = x := by
      ext i
      rw [Subsingleton.elim i 0]
    have d' := d
    rw [← e] at d'
    exact h (d'.comp (ev x) (f := fun t : ℝ => fun _ : Fin 1 => t) (by fun_prop))
  rw [fderiv_zero_of_not_differentiableAt hn, Function.comp_apply, deriv_zero_of_not_differentiableAt h]
  rfl

private lemma jets {n : ℕ} {B : ℝ} {x : Space 1} {f : ℝ → ℂ}
    (h : ∀ k ≤ n, ‖iteratedDeriv k f (ev x)‖ ≤ B) :
    jetBound B x n (f ∘ ev) := by
  induction n generalizing f with
  | zero => simpa [jetBound] using h 0 le_rfl
  | succ n ih =>
    refine ⟨by simpa using h 0 (Nat.zero_le _), fun i => ?_⟩
    rw [pd]
    exact ih fun k hk => by rw [← iteratedDeriv_succ']; exact h _ (Nat.succ_le_succ hk)

private lemma common {Z : ℝ} {a f g : Family} (hf : boundedJets Z a f)
    (hg : boundedJets Z a g) (n : ℕ) :
    ∃ B : ℝ, ∀ z : ℝ, |z| ≤ Z → ∀ x ∈ tsupport (a z), ∀ k ≤ n,
      ‖iteratedDeriv k (f z) x‖ ≤ B ∧ ‖iteratedDeriv k (g z) x‖ ≤ B := by
  choose F hF using hf
  choose G hG using hg
  obtain ⟨B,hB⟩ := ((Set.finite_Iic n).image (fun k => max (F k) (G k))).bddAbove
  exact ⟨B,fun z hz x hx k hk => ⟨(hF k z hz x hx).trans
    ((le_max_left _ _).trans (hB ⟨k,hk,rfl⟩)), (hG k z hz x hx).trans
    ((le_max_right _ _).trans (hB ⟨k,hk,rfl⟩))⟩⟩

private lemma decay {Z c : ℝ} {φ a : Family} {K : Set ℝ} (hk : IsCompact K)
    (hc : 0 < c) (hs : ∀ z : ℝ, |z| ≤ Z →
    ContDiff ℝ ∞ (a z) ∧ tsupport (a z) ⊆ K ∧ ∀ x ∈ tsupport (a z),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (φ z) y) ∧ (φ z x).im = 0 ∧ c ≤ ‖deriv (φ z) x‖)
    (ha : boundedJets Z a a) (hp : boundedJets Z a (fun z => deriv (φ z))) :
    rapid Z (exterior φ a) := by
  intro n
  obtain ⟨B,hB⟩ := common ha hp n
  obtain ⟨C,hC,h⟩ := nonstationaryUniform _ (hk.image
    (show Continuous (fun t : ℝ => fun _ : Fin 1 => t) by fun_prop)) n c B hc
  refine ⟨C,hC,?_⟩
  intro z L hz hL
  obtain ⟨sm,sup,ph⟩ := hs z hz
  have ec : Continuous ev := continuous_apply _
  have sub := tsupport_comp_subset_preimage (a z) ec
  unfold exterior
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp', div_eq_mul_inv]
  apply h (φ z ∘ ev) (a z ∘ ev) (sm.comp (by unfold ev; fun_prop)) _ _ L hL
  · exact fun x hx => ⟨ev x, sup (sub hx), funext fun i => congrArg x (Subsingleton.elim 0 i)⟩
  intro x hx
  obtain ⟨hs',he,hd⟩ := ph (ev x) (sub hx)
  have hj := hB z hz (ev x) (sub hx)
  refine ⟨?_,he.ge,?_,fun i => ?_,jets fun k hk' => (hj k hk').1⟩
  · filter_upwards [ec.continuousAt.eventually hs'] with y hy
    exact hy.comp y (by unfold ev; fun_prop)
  · simpa [energy,pd] using pow_le_pow_left₀ hc.le hd 2
  · rw [pd]
    exact jets fun k hk' => (hj k hk').2

private def P : Family := fun z t => realCubicPhase z t

private lemma derivP (z t : ℝ) : deriv (P z) t = ((t^2-z : ℝ) : ℂ) := by
  have h : HasDerivAt (realCubicPhase z) (t^2-z) t := by
    change HasDerivAt (fun u : ℝ => u^3/3-z*u) _ t
    convert (((hasDerivAt_id' t).pow 3).div_const 3).sub
      ((hasDerivAt_id' t).const_mul z) using 1
    norm_num
  exact h.ofReal_comp.deriv

private lemma smoothP : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) := by
  unfold P realCubicPhase
  exact (ofRealCLM.contDiff (n := ∞)).comp (f := fun p : ℝ × ℝ => p.2^3/3-p.1*p.2) (by fun_prop)

private lemma jetsP {Z R : ℝ} {a : Family}
    (h : ∀ z : ℝ, |z| ≤ Z → tsupport (a z) ⊆ Icc (-R) R) :
    boundedJets Z a (fun z => deriv (P z)) := by
  have sm (n : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (P p.1) p.2) := by
    induction n with
    | zero => simpa using smoothP
    | succ n ih =>
      let F := fun p : ℝ × ℝ => iteratedDeriv n (P p.1) p.2
      have e : (fun p : ℝ × ℝ => iteratedDeriv (n+1) (P p.1) p.2) =
          fun p => fderiv ℝ F p (0,1) := by
        funext p
        rw [iteratedDeriv_succ]
        exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
          (f := fun t => (p.1,t)) p.2 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
      rw [e]
      exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  intro n
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-Z) Z ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
      ((sm (n+1)).continuous.continuousOn)
  refine ⟨B,fun z hz t ht => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hB (z,t) ⟨abs_le.mp hz,h z hz ht⟩

private lemma signOn {S : Set (ℝ × ℝ)} (hs : IsPreconnected S)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) (hn : ∀ p ∈ S, f p ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ S, σ * f p = |f p| := by
  by_cases h : ∃ p ∈ S, f p < 0
  · obtain ⟨p,hp,he⟩ := h
    refine ⟨-1,Or.inr rfl,fun q hq => ?_⟩
    have nq : f q ≤ 0 := by
      by_contra! hq'
      obtain ⟨x,hx,h0⟩ := hs.intermediate_value hp hq hf (show (0 : ℝ) ∈ Icc _ _ from ⟨he.le,hq'.le⟩)
      exact hn x hx h0
    rw [abs_of_nonpos nq,neg_one_mul]
  push Not at h
  exact ⟨1,Or.inl rfl,fun p hp => by rw [one_mul,abs_of_nonneg (h p hp)]⟩

open Expansion

variable {R η Z : ℝ} {X b : Hol}

private lemma realDer (hx : AnalyticOnNhd ℂ X (domain R η))
    {z t : ℝ} (hz : |z| < η) (ht : |t| < R) :
    HasDerivAt (fun u : ℂ => X (u,z)) (jac X (t,z)) (t : ℂ) :=
  (hx _ (memD ht hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℂ => (u,(z : ℂ))) _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

private lemma jacAnalytic (hx : AnalyticOnNhd ℂ X (domain R η)) :
    AnalyticOnNhd ℂ (jac X) (domain R η) :=
  fun p hp => ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp
    (hx p hp).fderiv

private lemma orientation (hx : AnalyticOnNhd ℂ X (domain R η))
    (hr : ∀ z t : ℝ, |z| < η → |t| < R → X (t,z) = (Xr X z t : ℂ) ∧
      deriv (Xr X z) t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ z t : ℝ, |z| < η → |t| < R → σ * jac X (t,z) = (|deriv (Xr X z) t| : ℝ) := by
  have e (z t : ℝ) (hz : |z| < η) (ht : |t| < R) :
      jac X (t,z) = ↑(deriv (Xr X z) t) := by
    have d := realDer hx hz ht
    have h : HasDerivAt (Xr X z) (jac X (t,z)).re t := d.real_of_complex
    rw [h.deriv]
    apply d.comp_ofReal.unique
    apply h.ofReal_comp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with u hu
    exact (hr z u hz (abs_lt.mpr hu)).1
  let S := Ioo (-R) R ×ˢ Ioo (-η) η
  let f := fun p : ℝ × ℝ => (jac X (p.1,p.2)).re
  have he (p : ℝ × ℝ) (hp : p ∈ S) : f p = deriv (Xr X p.2) p.1 := by
    unfold f
    rw [e _ _ (abs_lt.mpr hp.2) (abs_lt.mpr hp.1),ofReal_re]
  have hf : ContinuousOn f S := by
    apply continuous_re.comp_continuousOn
    exact (jacAnalytic hx).continuousOn.comp
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ),(p.2 : ℂ))) (by fun_prop)
      (fun p hp => memD (abs_lt.mpr hp.1) (abs_lt.mpr hp.2))
  obtain ⟨σ,hs,hσ⟩ := signOn (isPreconnected_Ioo.prod isPreconnected_Ioo) hf
    (fun p hp => by rw [he p hp]; exact (hr _ _ (abs_lt.mpr hp.2) (abs_lt.mpr hp.1)).2)
  refine ⟨σ,hs,fun z t hz ht => ?_⟩
  have hp : (t,z) ∈ S := ⟨abs_lt.mp ht,abs_lt.mp hz⟩
  have eq := hσ (t,z) hp
  rw [he _ hp] at eq
  rw [e z t hz ht, ← ofReal_mul,eq]

private lemma analyticAmp (hx : AnalyticOnNhd ℂ X (domain R η))
    (hb : ∀ p ∈ domain R η, AnalyticAt ℂ b (X p,p.2)) (σ : ℝ) :
    AnalyticOnNhd ℂ (amplitude X b σ) (domain R η) := by
  intro p hp
  exact ((hb p hp).comp (f := fun q => (X q,q.2)) ((hx p hp).prod analyticAt_snd)).mul
    (analyticAt_const.mul (jacAnalytic hx p hp))

variable {χ : ℝ → ℂ} {ψ φ κ : Family} {σ z L r₀ : ℝ}

private lemma diffEq (hs : tsupport χ ⊆ Ioo (-R) R)
    (hp : tsupport (ψ z) ⊆ Ioo (-R) R)
    (hj : ∀ t : ℝ, |t| < R → σ * jac X (t,z) = (|deriv (Xr X z) t| : ℝ)) :
    diffAmp X b χ ψ z = fun t => (ψ z t - χ t) * amplitude X b σ (t,z) := by
  funext t
  by_cases ht : |t| < R
  · simp only [diffAmp,amplitude,hj t ht]
  simp [diffAmp,outside hs (le_of_not_gt ht),outside hp (le_of_not_gt ht)]

private lemma gap (hr : 0 ≤ r₀) (hz : |z| ≤ Z) (he : ∀ t, |t| ≤ r₀ → ψ z t = χ t)
    (t : ℝ) (ht : t ∈ tsupport (diffAmp X b χ ψ z)) : r₀^2 - Z ≤ |t^2-z| := by
  have hl : r₀ ≤ |t| := by
    by_contra! h
    apply (notMem_tsupport_iff_eventuallyEq.mpr _) ht
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp h)] with u hu
    simp [diffAmp,he u (abs_lt.mpr hu).le]
  apply le_trans _ (le_abs_self _)
  exact sub_le_sub (by simpa using pow_le_pow_left₀ (by assumption : 0 ≤ r₀) hl 2)
    ((le_abs_self z).trans hz)

private lemma diffDecay (hd : Z < η) (hr : 0 < r₀) (hZ : Z < r₀^2)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-R) R)
    (hp : ∀ z : ℝ, |z| ≤ Z → ContDiff ℝ ∞ (ψ z) ∧ tsupport (ψ z) ⊆ Ioo (-R) R ∧
      ∀ t, |t| ≤ r₀ → ψ z t = χ t)
    (hj : ∀ z t : ℝ, |z| < η → |t| < R → σ * jac X (t,z) = (|deriv (Xr X z) t| : ℝ))
    (ha : AnalyticOnNhd ℂ (amplitude X b σ) (domain R η))
    (hb : boundedJets Z (diffAmp X b χ ψ) (diffAmp X b χ ψ)) :
    rapid Z (fun z L => ∫ t, wave z L t * diffAmp X b χ ψ z t) := by
  have sub (z : ℝ) (hz : |z| ≤ Z) :
      tsupport (fun t => ψ z t - χ t) ⊆ Ioo (-R) R :=
    (tsupport_sub _ _).trans (union_subset (hp z hz).2.1 hs)
  have sup (z : ℝ) (hz : |z| ≤ Z) :
      tsupport (diffAmp X b χ ψ z) ⊆ Icc (-R) R :=
    tsupport_mul_subset_left.trans ((sub z hz).trans Ioo_subset_Icc_self)
  refine decay (φ := P) (K := Icc (-R) R) isCompact_Icc (sub_pos.mpr hZ) ?_ hb (jetsP sup)
  intro z hz
  have hz' := hz.trans_lt hd
  refine ⟨?_,sup z hz,fun t ht => ⟨?_,rfl,?_⟩⟩
  · rw [diffEq hs (hp z hz).2.1 (fun t => hj z t hz')]
    have sm := ampSm ((hp z hz).1.sub hc) (sub z hz) ha
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (sm.sm z t hz').comp (f := fun u => (z,u)) t (by fun_prop)
  · exact Eventually.of_forall fun y =>
      smoothP.contDiffAt.comp (f := fun u => (z,u)) y (by fun_prop)
  · rw [derivP,norm_real,Real.norm_eq_abs]
    exact gap hr.le hz (hp z hz).2.2 t ht

private lemma substitute {A : ℝ → ℝ}
    (hx : AnalyticOnNhd ℂ X (domain R η))
    (hr : ∀ t : ℝ, |t| < R → X (t,z) = (Xr X z t : ℂ))
    (hz : |z| < η)
    (hi : InjOn (Xr X z) (Ioo (-R) R))
    (h : ∀ t : ℝ, |t| < R → φ z (Xr X z t) = (A z + realCubicPhase z t : ℝ) ∧
      κ z (Xr X z t) = ψ z t)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-R) R)
    (hp : ContDiff ℝ ∞ (ψ z)) (ht : tsupport (ψ z) ⊆ Ioo (-R) R)
    (hj : ∀ t : ℝ, |t| < R → σ * jac X (t,z) = (|deriv (Xr X z) t| : ℝ))
    (ha : AnalyticOnNhd ℂ (amplitude X b σ) (domain R η)) (L : ℝ) :
    localPart R X b φ κ z L = exp (I * L * A z) *
      ((∫ t, wave z L t * (χ t * amplitude X b σ (t,z))) +
       (∫ t, wave z L t * diffAmp X b χ ψ z t)) := by
  have der (u : ℝ) (hu : u ∈ Ioo (-R) R) :
      HasDerivWithinAt (Xr X z) (deriv (Xr X z) u) (Ioo (-R) R) u := by
    have d : HasDerivAt (Xr X z) (jac X (u,z)).re u :=
      (realDer hx hz (abs_lt.mpr hu)).real_of_complex
    exact d.differentiableAt.hasDerivAt.hasDerivWithinAt
  have h1 : Integrable (fun t => wave z L t * (χ t * amplitude X b σ (t,z))) :=
    (ampSm hc hs ha).int hz (contE z L)
  have h2 : Integrable (fun t => wave z L t * diffAmp X b χ ψ z t) := by
    rw [diffEq hs ht hj]
    exact (ampSm (hp.sub hc) ((tsupport_sub _ _).trans (union_subset ht hs)) ha).int hz
      (contE z L)
  unfold localPart
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der hi,
    ← integral_add h1 h2, ← integral_const_mul, diffEq hs ht hj]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-R) R)
    (f := fun t => exp (I * L * A z) * (wave z L t * (χ t * amplitude X b σ (t,z)) +
      wave z L t * ((ψ z t - χ t) * amplitude X b σ (t,z))))]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht'
    have hu := abs_lt.mpr ht'
    dsimp only
    rw [(h t hu).1,(h t hu).2,ofReal_add,mul_add,Complex.exp_add,real_smul]
    simp only [wave,amplitude,hj t hu,hr t hu]
    ring
  · intro t hnot
    have hu := le_of_not_gt (mt abs_lt.mp hnot)
    simp [outside hs hu,outside ht hu]

private lemma errorBound {D L : ℝ} (n : ℕ) (hd : 0 ≤ D) (hl : 1 ≤ L) :
    D / L^(n+1) ≤ D / L^n * L ^ (-1 / 3 : ℝ) := by
  have hp : 0 < L := by linarith
  rw [pow_succ,← div_div, div_eq_mul_inv (D / L^n)]
  exact mul_le_mul_of_nonneg_left
    (by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    (by positivity)

private lemma combine {u v w s : ℂ} {A L C D E : ℝ} {n : ℕ}
    (hl : 1 ≤ L) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hu : ‖u - s‖ ≤ C / L^n * L ^ (-1 / 3 : ℝ))
    (hv : ‖v‖ ≤ D / L^(n+1)) (hw : ‖w‖ ≤ E / L^(n+1)) :
    ‖exp (I * L * A) * (u + v) + w - exp (I * L * A) * s‖ ≤
      (C + D + E) / L^n * L ^ (-1 / 3 : ℝ) := by
  have h : ‖exp (I * L * A)‖ = 1 := by simp [Complex.norm_exp]
  rw [show exp (I * L * A) * (u + v) + w - exp (I * L * A) * s =
    exp (I * L * A) * (u - s + v) + w by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,h,one_mul,add_div,add_div,add_mul,add_mul]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hu
    (hv.trans (errorBound n hd hl)))) (hw.trans (errorBound n he hl))

theorem transfer : Specs.JointExpansions.AN15.Transfer.transfer := by
  intro R η r r₀ Z X b A φ κ ψ a χ hr hR hr₀ hZ hη hz hz₀ hx hb hreal
    hchart hc hs hone hp hjets hout ha hφ
  obtain ⟨σ,hσ,hj⟩ := orientation hx hreal
  have han := analyticAmp hx hb σ
  have hdiff := diffDecay hη hr₀ hz₀ hc hs hp hj han hjets
  obtain ⟨K,hK,c,hc',hk⟩ := hout
  have hext := decay hK hc' hk ha hφ
  obtain ⟨d,hd,hdη,hdR,f,α,β,H,hf,hstep,hexp⟩ :=
    JointExpansions.AN15.cubicExpansion R η r Z _ χ hr hR hZ hη hz han hc hs hone
  refine ⟨σ,hσ,hj,han,fun z hz' => gap hr₀.le hz' (hp z hz').2.2,
    hdiff,hext,d,hd,hdη,hdR,f,α,β,H,hf,hstep,?_⟩
  intro n hn
  obtain ⟨C,hC,hmain⟩ := hexp n hn
  obtain ⟨D,hD,hcut⟩ := hdiff (n+1)
  obtain ⟨E,hE,hout'⟩ := hext (n+1)
  refine ⟨C+D+E,by positivity,?_⟩
  intro z L hzz hl
  have hz' := hzz.trans_lt hη
  obtain ⟨hi,hp'⟩ := hchart z hzz
  obtain ⟨sm,sup,_⟩ := hp z hzz
  rw [substitute hx (fun t ht => (hreal z t hz' ht).1) hz' hi hp' hc hs sm sup
    (fun t => hj z t hz') han L]
  exact combine hl hD hE (hmain z L hzz hl) (hcut z L hzz hl) (hout' z L hzz hl)

end JointExpansions.AN15.RealTransfer
