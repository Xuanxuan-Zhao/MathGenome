import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselCoefficients
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle
import Mathlib.Analysis.Analytic.IsolatedZeros
import Batteries.Tactic.OpenPrivate

open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open _root_.Specs.JointExpansions.AN14 _root_.Specs.JointExpansions.AN15
open Division Transfer
open private box small from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
open private coefficients from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle
namespace Coeff

private lemma extend {l x r : ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo l r)) (hg : AnalyticOnNhd ℝ g (Ioo l r))
    (hx : x ∈ Ioo l r) (h : ∀ᶠ y in 𝓝 x, x < y → f y = g y) :
    EqOn f g (Ioo l r) := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioo hx
  refine Frequently.filter_mono ?_ (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun y hy => ne_of_gt hy))
  apply Eventually.frequently
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hxy
  exact hy hxy

private lemma extendReal {R : ℝ} (hr : 0 < R) {F : ℂ → ℂ}
    (ha : ∀ t : ℝ, |t| < R → AnalyticAt ℂ F ↑t)
    (h : ∀ᶠ t : ℝ in 𝓝 0, conj (F ↑t) = F ↑t) :
    ∀ t : ℝ, |t| < R → conj (F ↑t) = F ↑t := by
  have an : AnalyticOnNhd ℝ (fun t : ℝ => (F ↑t).im) (Ioo (-R) R) :=
    fun t ht => (Complex.imCLM.analyticAt _).comp
      ((ha t (abs_lt.mpr ht)).restrictScalars.comp (f := Complex.ofReal)
        (Complex.ofRealCLM.analyticAt t))
  intro t ht
  apply Complex.conj_eq_iff_im.mpr
  exact extend an (g := fun _ => 0) analyticOnNhd_const (x := 0) ⟨neg_lt_zero.mpr hr,hr⟩
    (h.mono fun _ e _ => Complex.conj_eq_iff_im.mp e) (abs_lt.mp ht)

private lemma realD {F : ℂ → ℂ} {x : ℝ} (ha : AnalyticAt ℂ F ↑x)
    (h : ∀ᶠ t : ℝ in 𝓝 x, conj (F ↑t) = F ↑t) :
    conj (deriv F ↑x) = deriv F ↑x := by
  have e : (fun y : ℝ => (F y * Complex.I).re) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    simp [Complex.conj_eq_iff_im.mp hy]
  have he := (ha.differentiableAt.hasDerivAt.mul_const Complex.I).real_of_complex.deriv.symm.trans e.deriv_eq
  simpa [Complex.conj_eq_iff_im] using he

variable {R η : ℝ} {a : Hol} {f H : ℕ → Hol} {α β : ℕ → ℂ → ℂ}

private lemma realSteps (hd : coefficientDivision R η a f α β H)
    (hr : 0 < R) (hs : η < R^2) {v : ℂ} (hv : ‖v‖ < η)
    {u : ℝ} (hu : 0 < u) (e : (u : ℂ)^2 = v)
    (base : ∀ᶠ t : ℝ in 𝓝 0, conj (a (t,v)) = a (t,v)) (j : ℕ) :
    conj (α j v) = α j v ∧ conj (β j v) = β j v := by
  have vn : v ≠ 0 := e ▸ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hu.ne')
  have ur : |u| < R := by
    have h := hv.trans hs
    rw [← e,norm_pow,Complex.norm_real,Real.norm_eq_abs] at h
    nlinarith
  have sliceAn {G : Hol} (h : AnalyticOnNhd ℂ G (domain R η)) (t : ℝ) (ht : |t| < R) :
      AnalyticAt ℂ (fun w : ℂ => G (w,v)) ↑t :=
    (h (↑t,v) ⟨by simpa,by simpa⟩).comp (f := fun w : ℂ => (w,v))
      (analyticAt_id.prod analyticAt_const)
  let P := fun i : ℕ => ∀ t : ℝ, |t| < R → conj (f i (t,v)) = f i (t,v)
  have ab (i : ℕ) (h : P i) : conj (α i v) = α i v ∧ conj (β i v) = β i v := by
    obtain ⟨ea,eb⟩ := (hd.2 i).2.1.2.2.1 v ↑u hv vn e
    have hm := h (-u) (by simpa)
    rw [Complex.ofReal_neg] at hm
    simp [ea,eb,h u ur,hm,map_ofNat]
  apply ab
  induction j with
  | zero =>
    apply extendReal hr (sliceAn (hd.2 0).1)
    rwa [hd.1]
  | succ i ih =>
    obtain ⟨ca,cb⟩ := ab i ih
    obtain ⟨_,_,ha,div⟩ := (hd.2 i).2.1.1
    have ch : ∀ t : ℝ, |t| < R → conj (H i (t,v)) = H i (t,v) := by
      apply extendReal hr (sliceAn ha)
      have cn : Continuous (fun t : ℝ => (t : ℂ)^2 - v) := by fun_prop
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| < R by simpa)),
        (cn.continuousAt (x := 0)).eventually_ne (show ((0:ℝ) : ℂ)^2 - v ≠ 0 by simpa)] with t ht hn
      have eq := ih t ht
      have cv : conj v = v := by rw [← e]; simp
      rw [div _ _ (by simpa using ht) hv,map_add,map_add,map_mul,map_mul,map_sub,map_pow,
        Complex.conj_ofReal,ca,cb,cv] at eq
      exact mul_left_cancel₀ hn (add_left_cancel eq)
    intro t ht
    rw [(hd.2 i).2.2]
    exact realD (sliceAn ha t ht)
      ((continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun y hy => ch y hy)

private lemma hessian {F : ℂ → ℂ} {u z v b : ℂ}
    (ha : AnalyticAt ℂ F u) (hn : deriv F u ≠ 0) (hu : u^2 = v)
    (eq : ∀ᶠ w in 𝓝 u, F w - z * Complex.sin (F w) = b + cubicPhase v w) :
    deriv F u ^ 4 * (z^2-1) = 4*v := by
  have first : (fun w => (1-z*Complex.cos (F w))*deriv F w) =ᶠ[𝓝 u]
      fun w => w^2-v := by
    filter_upwards [ha.eventually_analyticAt,eq.eventually_nhds] with w hw he
    have D := hw.differentiableAt.hasDerivAt
    have E : (fun y => F y - z * Complex.sin (F y)) =ᶠ[𝓝 w]
        fun y => b + (y^3/3 - v*y) := he
    have h := E.deriv_eq
    have d := hasDerivAt_id' w
    have h := (D.sub (D.csin.const_mul z)).deriv.symm.trans (h.trans
      ((((d.pow 3).div_const 3).sub (d.const_mul v)).const_add b).deriv)
    norm_num at h
    linear_combination h
  have hc : 1-z*Complex.cos (F u) = 0 :=
    (mul_eq_zero.mp (first.self_of_nhds.trans (sub_eq_zero.mpr hu))).resolve_right hn
  have h := first.deriv_eq
  have h := (((ha.differentiableAt.hasDerivAt.ccos.const_mul z).const_sub 1).mul
      ha.deriv.differentiableAt.hasDerivAt).deriv.symm.trans (h.trans
      (((hasDerivAt_id' u).pow 2).sub_const v).deriv)
  rw [hc] at h
  have h2 : z*Complex.sin (F u)*deriv F u^2 = 2*u := by
    norm_num at h
    linear_combination h
  have trig : (z*Complex.sin (F u))^2 = z^2-1 := by
    linear_combination z^2 * Complex.sin_sq_add_cos_sq (F u) + (1+z*Complex.cos (F u))*hc
  rw [← trig,← hu]
  linear_combination (z*Complex.sin (F u)*deriv F u^2 + 2*u)*h2

private lemma criticalPower {A ζ : ℂ → ℂ} {t X : Hol}
    (chart : normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), inverseJacobian X p ≠ 0 → p.1^2 = ζ p.2 →
      inverseJacobian X p ^ 4 * ((1+p.2)^2-1) = 4*ζ p.2 := by
  obtain ⟨_,_,_,_,_,r,ρ,δ,_,hρ,hδ,_,_,_,ax,h⟩ := chart
  filter_upwards [(small hρ).prod_inl_nhds (0 : ℂ), (small hδ).prod_inr_nhds (0 : ℂ)]
    with p hp hs
  intro hn hu
  apply hessian (F := fun w => X (w,p.2)) (b := A p.2) _ hn hu
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with w hw
    obtain ⟨hx,et⟩ := (h _ hs).2.2 w hw
    have E := (h _ hs).1 _ hx
    rw [et] at E
    exact E
  · exact (ax p ⟨by simpa using hp,by simpa using hs⟩).comp
      (f := fun w => (w,p.2)) (analyticAt_id.prod analyticAt_const)

private lemma onInterval {v : ℝ → ℂ} {α β : ℕ → ℂ → ℂ}
    (ha : ∀ᶠ z in 𝓝 (1 : ℝ), AnalyticAt ℝ v z ∧
      (∀ j, AnalyticAt ℝ (α j ∘ v) z ∧ AnalyticAt ℝ (β j ∘ v) z) ∧
      β 0 (v z) = 0 ∧ 0 < (α 0 (v z)).re)
    (he : ∀ᶠ z in 𝓝 (1 : ℝ), 1 < z →
      (∀ j, conj (α j (v z)) = α j (v z) ∧ conj (β j (v z)) = β j (v z)) ∧
      (α 0 (v z)).re ^ 4 * (z^2-1) = 4 * (v z).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z-1| < 2*δ →
        (∀ j, AnalyticAt ℝ (fun y => (α j (v y)).re) z ∧
          AnalyticAt ℝ (fun y => (β j (v y)).re) z ∧
          α j (v z) = ↑(α j (v z)).re ∧ β j (v z) = ↑(β j (v z)).re) ∧
        (β 0 (v z)).re = 0 ∧ 0 < (α 0 (v z)).re ∧
        (z ≠ 1 → (α 0 (v z)).re ^ 4 = 4 * (v z).re / (z^2 - 1)) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ha.and (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let U := Ioo (1-r) (1+r)
  have sub : U ⊆ ball 1 r := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have one : (1:ℝ) ∈ U := ⟨by linarith,by linarith⟩
  have reality {F : ℝ → ℂ} (an : AnalyticOnNhd ℝ F U)
      (cv : ∀ᶠ y in 𝓝 (1:ℝ), 1 < y → conj (F y) = F y) :
      ∀ z ∈ U, F z = ↑(F z).re := by
    have im : AnalyticOnNhd ℝ (fun y => (F y).im) U :=
      fun y hy => (Complex.imCLM.analyticAt _).comp (an y hy)
    intro z hz
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (extend im (g := fun _ => 0) analyticOnNhd_const one
        (cv.mono fun y e hy => Complex.conj_eq_iff_im.mp (e hy)) hz))).symm
  refine ⟨r/2,half_pos hr,fun z hz => ?_⟩
  have zu : z ∈ U := by
    rw [abs_lt] at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨⟨_,an,b0,pos⟩,zp⟩ := h (sub zu)
  refine ⟨fun j => ⟨(Complex.reCLM.analyticAt _).comp (an j).1,
    (Complex.reCLM.analyticAt _).comp (an j).2,?_,?_⟩,by simp [b0],pos,?_⟩
  · exact reality (F := α j ∘ v) (fun y hy => ((h (sub hy)).1.2.1 j).1)
      (he.mono fun y e hy => ((e hy).1 j).1) z zu
  · exact reality (F := β j ∘ v) (fun y hy => ((h (sub hy)).1.2.1 j).2)
      (he.mono fun y e hy => ((e hy).1 j).2) z zu
  intro zn
  apply (eq_div_iff (show z^2-1 ≠ 0 by
    have := mul_ne_zero (sub_ne_zero.mpr zn) (show z+1 ≠ 0 by linarith)
    convert this using 1
    ring)).mpr
  have L : AnalyticOnNhd ℝ (fun y => (α 0 (v y)).re ^ 4 * (y^2-1)) U :=
    fun y hy => (((Complex.reCLM.analyticAt _).comp ((h (sub hy)).1.2.1 0).1).pow 4).mul
      ((analyticAt_id.pow 2).sub analyticAt_const)
  have T : AnalyticOnNhd ℝ (fun y => 4 * (v y).re) U :=
    fun y hy => analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp (h (sub hy)).1.1)
  exact extend L T one (he.mono fun y e hy => (e hy).2) zu
end Coeff

open Coeff
set_option maxHeartbeats 800000 in
theorem besselCoefficients : besselCoefficientsType := by
  intro A ζ g t X R η chart az dz rz odd realX j0 inv hr hη hs a ha even
  refine ⟨AN15.cubicDivision R η hr hη hs a ha,?_⟩
  intro f α β H hd v c d
  have z0 := chart.2.2.1
  have g0 : g 0 = 0 := by simpa only [z0] using inv.self_of_nhds
  have origin : a (0,0) = besselScale := by simp only [a,g0,j0]
  obtain ⟨aa,bb,hh,st,aa0,bb0⟩ := coefficients hr hη hs ha origin
    (fun x y hx hy => even (x,y) ⟨by simpa,by simpa⟩)
  have st0 := (hd.2 0).2.1
  rw [hd.1] at st0
  obtain ⟨ea,eb,_⟩ := st0.2.1 aa bb hh st.1
  have v0 : v 1 = 0 := by simp [v,z0]
  have val : α 0 (v 1) = besselScale := by
    rw [v0,ea (mem_ball_self hη),aa0]
  refine ⟨by simp [c,val],?_⟩
  apply onInterval (α := α) (β := β) (v := v)
  · obtain ⟨_,_,_,_,_,_,_,δ,_,_,hδ,_,an,_⟩ := chart
    have inner : AnalyticAt ℝ (fun z : ℝ => (↑(z-1) : ℂ)) 1 :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have av : AnalyticAt ℝ v 1 :=
      (an _ (show (↑((1:ℝ)-1) : ℂ) ∈ ball 0 δ by simpa)).restrictScalars.comp
        (f := fun z : ℝ => (↑(z-1) : ℂ)) inner
    have hv : v 1 ∈ ball 0 η := v0.symm ▸ mem_ball_self hη
    have cp : ContinuousAt (fun y => (α 0 (v y)).re) 1 :=
      Complex.continuous_re.continuousAt.comp (((st0.1.1 _ hv).restrictScalars.comp av).continuousAt)
    have pos : 0 < (α 0 (v 1)).re := by
      rw [val,Complex.ofReal_re]
      exact Real.rpow_pos_of_pos (by norm_num) _
    filter_upwards [av.eventually_analyticAt,av.continuousAt.eventually (isOpen_ball.eventually_mem hv),
      cp.eventually (lt_mem_nhds pos)] with z vz hz hp
    refine ⟨vz,fun j => ?_,(eb hz).trans (bb0 _ (by simpa using hz)),hp⟩
    exact ⟨(((hd.2 j).2.1.1.1 _ hz).restrictScalars.comp vz),
      (((hd.2 j).2.1.1.2.1 _ hz).restrictScalars.comp vz)⟩
  obtain ⟨_,_,δ,hδ,act⟩ := besselAction A ζ t X chart az dz rz odd
  obtain ⟨r,rp,boxR⟩ := box (realX.and (criticalPower chart))
  let s := fun z : ℝ => (↑(z-1) : ℂ)
  let u := fun z : ℝ => Real.sqrt (v z).re
  have ts : Tendsto s (𝓝 1) (𝓝 0) := by
    simpa [s] using (show Continuous s by unfold s; fun_prop).tendsto 1
  have tv : Tendsto v (𝓝 1) (𝓝 0) := by
    simpa only [z0,v,s,Function.comp_def] using dz.continuousAt.tendsto.comp ts
  have tu : Tendsto (fun z => (u z : ℂ)) (𝓝 1) (𝓝 0) := by
    simpa [Function.comp_def,u] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp (Complex.continuous_re.continuousAt.tendsto.comp tv))
  filter_upwards [ts.eventually inv,ts.eventually (small rp),tu.eventually (small rp),
    tv.eventually (small hη),Metric.ball_mem_nhds (1:ℝ) (show 0 < 2*δ by positivity)] with z iz sz uz vz hz
  intro hz1
  obtain ⟨_,eq,plus,_⟩ := act z (by simpa [Real.dist_eq] using hz)
  have up : 0 < u z := Real.sqrt_pos.2 (plus hz1).1
  have sq : (u z : ℂ)^2 = v z := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (plus hz1).1.le]
    exact eq.symm
  change g (v z) = s z at iz
  have base : ∀ᶠ w : ℝ in 𝓝 0, conj (a (w,v z)) = a (w,v z) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp] with w hw
    simp only [a,iz]
    exact ((boxR w (s z) (by simpa using (show |w| ≤ r by simpa using
      (Metric.mem_ball.mp hw).le)) sz.le).1 (Complex.conj_ofReal _) (Complex.conj_ofReal _)).1
  have reality := realSteps hd hr hs vz up sq base
  refine ⟨reality,?_⟩
  have br := boxR (u z) (s z) uz.le sz.le
  have jp := (br.1 (Complex.conj_ofReal _) (Complex.conj_ofReal _)).2
  have jn : inverseJacobian X (u z,s z) ≠ 0 := fun e => by simp [e] at jp
  have pow := br.2 jn sq
  have ur : ‖(u z : ℂ)‖ < R := by
    have h := vz.trans hs
    rw [← sq,norm_pow] at h
    nlinarith
  have lead : α 0 (v z) = inverseJacobian X (u z,s z) := by
    have vn : v z ≠ 0 := sq ▸ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr up.ne')
    rw [(st0.2.2.1 _ _ vz vn sq).1,even (u z,v z) ⟨by simpa using ur,by simpa using vz⟩]
    simp only [a,iz]
    ring
  have ident : 1 + s z = (z : ℂ) := by simp [s]
  change inverseJacobian X (u z,s z) ^ 4 * ((1+s z)^2-1) = 4*v z at pow
  rw [ident,← lead] at pow
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.conj_eq_iff_re.mp (reality 0).1,← eq]
  exact pow

end JointExpansions.AN14
