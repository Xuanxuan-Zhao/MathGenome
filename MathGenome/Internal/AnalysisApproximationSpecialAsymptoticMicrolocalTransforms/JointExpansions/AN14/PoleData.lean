import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PoleData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ChartReduction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.UniformExistence
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Filter Topology Asymptotics
namespace JointExpansions.AN14.Painleve
open ChartRow
variable {a : ℂ} {q g : ℂ → ℂ}

private lemma splitGerm (h : AnalyticAt ℂ g a) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ ∀ t, g t = g a + (t-a)*f t := by
  obtain ⟨p,hp⟩ := h
  refine ⟨dslope g a, ⟨_,hp.has_fpower_series_dslope_fslope⟩, fun t => ?_⟩
  rw [← smul_eq_mul, sub_smul_dslope, add_sub_cancel]

private lemma orderI (p : Parameters) (h : MeromorphicSolutionAt .I p a q)
    (ho : meromorphicOrderAt q a < 0) : meromorphicOrderAt q a = -2 := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ho.ne_top
  have hn' : n < 0 := by exact_mod_cast (hn.trans_lt ho)
  have hd := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn'.ne) hn.symm
  have he := meromorphicOrderAt_deriv_eq_sub_one
    (by exact_mod_cast (show n-1 ≠ 0 by omega)) hd
  have hm : MeromorphicAt (fun _ : ℂ => (6 : ℂ)) a := by fun_prop
  have ht : AnalyticAt ℂ (fun t => t) a := by fun_prop
  have hs : meromorphicOrderAt ((fun _ : ℂ => (6 : ℂ)) * q^2) a = ↑(n+n) := by
    rw [meromorphicOrderAt_mul hm (h.2.1.pow _), meromorphicOrderAt_pow h.2.1,
      meromorphicOrderAt_const, ← hn, WithTop.coe_add]
    norm_num
    rw [← WithTop.coe_ofNat, ← WithTop.coe_mul, ← WithTop.coe_add, two_mul]
  have eq : deriv (deriv q) =ᶠ[𝓝[≠] a] (fun _ : ℂ => (6 : ℂ)) * q^2 + (fun t => t) := by
    filter_upwards [h.2.2] with t ht
    simpa [rhs,A,B,C] using ht.2
  rw [meromorphicOrderAt_congr eq, meromorphicOrderAt_add_eq_left_of_lt ht.meromorphicAt
    (hs.trans_lt (lt_of_lt_of_le (by exact_mod_cast (show n+n < 0 by omega))
      ht.meromorphicOrderAt_nonneg)), hs, WithTop.coe_eq_coe] at he
  rw [← hn, show n = -2 by omega]
  norm_num

private def D (a : ℂ) (n : ℤ) (g : ℂ → ℂ) (t : ℂ) :=
  (n : ℂ)*g t + (t-a)*deriv g t

private lemma powerD (n : ℤ) (hg : AnalyticAt ℂ g a) :
    ∀ᶠ t in 𝓝[≠] a, HasDerivAt (fun z => (z-a)^n * g z)
      ((t-a)^(n-1)*D a n g t) t := by
  filter_upwards [hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht h
  have hw : t-a ≠ 0 := sub_ne_zero.mpr h
  have e := ((hasDerivAt_zpow n (t-a) (Or.inl hw)).comp t
    ((hasDerivAt_id' t).sub_const a)).mul ht.differentiableAt.hasDerivAt
  convert! e using 1
  simp only [D, Function.comp_apply, zpow_sub₀ hw]
  field_simp

private lemma atCenter {f h : ℂ → ℂ} (hf : AnalyticAt ℂ f a) (hh : AnalyticAt ℂ h a)
    (e : f =ᶠ[𝓝[≠] a] h) : f a = h a :=
  tendsto_nhds_unique_of_eventuallyEq hf.continuousAt.continuousWithinAt
    hh.continuousAt.continuousWithinAt e

private lemma factorPrimitive (n : ℕ) (hq : AnalyticAt ℂ q a) (hz : q a = 0)
    (hg : AnalyticAt ℂ g a) (he : ∀ᶠ t in 𝓝[≠] a, deriv q t = (t-a)^n*g t) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ ∀ᶠ t in 𝓝[≠] a, q t = (t-a)^(n+1)*f t := by
  induction n generalizing g with
  | zero =>
    obtain ⟨f,hf,e⟩ := splitGerm hq
    exact ⟨f,hf,Eventually.of_forall fun t => by simpa [hz] using e t⟩
  | succ n ih =>
    have hm : AnalyticAt ℂ (fun t => (t-a)*g t) a := by fun_prop
    obtain ⟨f,hf,e⟩ := ih hm (by filter_upwards [he] with t ht; rw [ht,pow_succ,mul_assoc])
    have ef : q =ᶠ[𝓝[≠] a] fun t => (t-a)^((n:ℤ)+1)*f t := by
      simpa only [← Int.natCast_succ, zpow_natCast, EventuallyEq] using e
    have ha : AnalyticAt ℂ (D a (n+1) f) a := by unfold D; fun_prop
    have ee := atCenter ha hm (by
      filter_upwards [ef.nhdsNE_deriv, powerD (n+1) hf, he, self_mem_nhdsWithin]
        with t et hd ht hn
      rw [et, hd.deriv, add_sub_cancel_right, zpow_natCast, pow_succ, mul_assoc] at ht
      exact mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hn)) ht)
    have hz' : f a = 0 := by
      simp [D] at ee
      exact ee.resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨l,hl,el⟩ := splitGerm hf
    refine ⟨l,hl,?_⟩
    filter_upwards [e] with t ht
    rw [ht,el t,hz',zero_add, pow_succ _ (n+1),mul_assoc]

open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits

private lemma pairODE (F G : ℂ → ℂ → ℂ → ℂ) (a b : ℂ)
    (h : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => (F z.1 z.2.1 z.2.2,G z.1 z.2.1 z.2.2))
      (a,0,b)) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u a ∧ AnalyticAt ℂ v a ∧ u a = 0 ∧ v a = b ∧
      ∀ᶠ t in 𝓝 a, deriv u t = F t (u t) (v t) ∧ deriv v t = G t (u t) (v t) := by
  let H : FieldPoint 2 0 → State 2 := fun z => ![F (z 0) (z 1) (z 2),G (z 0) (z 1) (z 2)]
  let x := fieldPoint a (![0,b] : State 2) (0 : State 0)
  have ha : AnalyticAt ℂ H x := by
    have hk : AnalyticAt ℂ (fun z : FieldPoint 2 0 => (z 0,z 1,z 2)) x := by
      have hpr (i : Fin 3) : AnalyticAt ℂ (fun z : FieldPoint 2 0 => z i) x :=
        (ContinuousLinearMap.proj i : FieldPoint 2 0 →L[ℂ] ℂ).analyticAt _
      exact (hpr 0).prod ((hpr 1).prod (hpr 2))
    have hh := h.comp (f := fun z : FieldPoint 2 0 => (z 0,z 1,z 2)) hk
    apply AnalyticAt.pi (f := fun i z => H z i)
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.fst ℂ ℂ ℂ |>.analyticAt _).comp hh
    · exact (ContinuousLinearMap.snd ℂ ℂ ℂ |>.analyticAt _).comp hh
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨r,hr,y,hy,hd,_⟩ := localExistence (n := 2) (m := 0) (f := H) ho
    (coordinateHolomorphicOn_of_analyticOnNhd ho (fun _ hz => hU hz))
    (η := a) (ξ := ![0,b]) (p := 0) hx
  have e : ∀ᶠ t in 𝓝 a, ∀ i, HasDerivAt (fun s => y s i) (H (fieldPoint t (y t) (0 : State 0)) i) t := by
    filter_upwards [Metric.ball_mem_nhds a hr] with t ht
    exact hasDerivAt_pi.mp (hd t ht).2
  change y a = ![0,b] at hy
  exact ⟨fun t => y t 0, fun t => y t 1,
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (e.mono fun _ h => (h 0).differentiableAt),
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (e.mono fun _ h => (h 1).differentiableAt),
    by simp [hy], by simp [hy], e.mono fun _ h => ⟨(h 0).deriv,(h 1).deriv⟩⟩

private def U (a b t : ℂ) :=
  (t-a) + a/20*(t-a)^5 + 1/12*(t-a)^6 + b/7*(t-a)^7

private lemma Ud (a b t : ℂ) :
    HasDerivAt (U a b) (1 + a/4*(t-a)^4 + 1/2*(t-a)^5 + b*(t-a)^6) t := by
  have h := (hasDerivAt_id' t).sub_const a
  convert! (((h.add ((h.pow 5).const_mul (a/20))).add ((h.pow 6).const_mul (1/12))).add
    ((h.pow 7).const_mul (b/7))) using 1
  norm_num
  ring

private lemma chartTaylor {u v : ℂ → ℂ} (p : Parameters)
    (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a) (h0 : u a = 0)
    (he : ∀ᶠ t in 𝓝 a, deriv u t = IInf.velocity p 1 t (u t) (v t)) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l a ∧
      ∀ᶠ t in 𝓝[≠] a, u t = U a (v a) t + (t-a)^8*l t := by
  obtain ⟨f,hf,ef⟩ := splitGerm hu
  have hd := hu.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
  have h1 : AnalyticAt ℂ (fun t => t*f t^4/4+(t-a)*f t^5/4+(t-a)^2*f t^6*v t) a := by fun_prop
  obtain ⟨g,hg,eg⟩ := factorPrimitive (q := fun t => u t - (t-a)) 4
    (by fun_prop) (by simp [h0]) h1 (by
      filter_upwards [hd, he.filter_mono nhdsWithin_le_nhds] with t ht et
      rw [(ht.differentiableAt.hasDerivAt.fun_sub ((hasDerivAt_id' t).sub_const a)).deriv,
        et, ef t, h0]
      simp only [velocity,F,k]
      ring)
  obtain ⟨j,hj,ej⟩ := splitGerm hv
  let m := fun t => 1+(t-a)^4*g t
  have hm : AnalyticAt ℂ m a := by unfold m; fun_prop
  let r := fun t => t*(t-a)*g t*(m t+1)*(m t^2+1)/4 +
    (t-a)^2*g t*(m t^4+m t^3+m t^2+m t+1)/4 +
    (t-a)^3*g t*(m t^3+1)*(m t^2+m t+1)*v t + j t
  have hr : AnalyticAt ℂ r a := by unfold r; fun_prop
  obtain ⟨l,hl,el⟩ := factorPrimitive (q := fun t => u t - U a (v a) t) 7
    (by unfold U; fun_prop) (by simp [U,h0]) hr (by
      filter_upwards [hd, he.filter_mono nhdsWithin_le_nhds,eg] with t ht et e
      rw [(ht.differentiableAt.hasDerivAt.fun_sub (Ud a (v a) t)).deriv,et]
      change u t - (t-a) = (t-a)^5*g t at e
      simp only [velocity,F,k,r,m,sub_eq_iff_eq_add.mp e,ej t]
      generalize g t = G, j t = J
      generalize hw : t-a = w
      rw [show t = w+a by linear_combination hw]
      ring)
  exact ⟨l,hl,el.mono fun t ht => (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)⟩

private lemma big {f : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ t in 𝓝[≠] a, f t = (t-a)^5*g t) :
    f =O[𝓝[≠] a] (fun t => (t-a)^5) := by
  apply IsBigO.of_bound (‖g a‖+1)
  filter_upwards [he, (hg.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖g a‖ < ‖g a‖+1 by linarith))).filter_mono nhdsWithin_le_nhds] with t ht hb
  rw [ht,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _)

private lemma reciprocal (w a b l x : ℂ) (hw : w ≠ 0)
    (hx : x = a/20+w/12+b/7*w^2+w^3*l) (hn : 1+w^4*x ≠ 0) :
    1/(w*(1+w^4*x))^2 - (1/w^2-a/10*w^2-1/6*w^3+(-2*b/7)*w^4) =
      w^5*(w*x^2*(3+2*w^4*x)/(1+w^4*x)^2-2*l) := by
  have e : 1/w^2-a/10*w^2-1/6*w^3+(-2*b/7)*w^4 =
      1/w^2-2*w^2*x+2*w^5*l := by rw [hx]; ring
  rw [e]
  field_simp
  ring

theorem realizePole : Spec.realizePole := by
  intro p a c
  have hs : IInf.sign p 1 := by simp [sign]
  have hb : a ∈ base IInf.energy.equation := Set.mem_univ _
  obtain ⟨G,hG⟩ := reduction IInf p 1 a trivial hs hb ((chartI p trivial a hb).1 1 hs)
  obtain ⟨u,v,hu,hv,h0,hb',he⟩ := pairODE _ _ a (-7*c/2) (hG.self_of_nhds _).1
  have eu := he.mono fun _ h => h.1
  have du : deriv u a = 1 := by simpa [velocity,F,k,h0] using eu.self_of_nhds
  have hc : c = -2*v a/7 := by rw [hb']; ring
  refine ⟨u,v,hu,hv,h0,du,hc,eu,?_⟩
  obtain ⟨l,hl,el⟩ := chartTaylor p hu hv h0 eu
  let x := fun t => a/20+(t-a)/12+v a/7*(t-a)^2+(t-a)^3*l t
  let d := fun t => 1+(t-a)^4*x t
  have hx : AnalyticAt ℂ x a := by unfold x; fun_prop
  have hd : AnalyticAt ℂ d a := by unfold d; fun_prop
  have dz : d a ≠ 0 := by simp [d]
  have en : ∀ᶠ t in 𝓝[≠] a, u t = (t-a)*d t ∧ t-a ≠ 0 ∧ d t ≠ 0 := by
    filter_upwards [el,self_mem_nhdsWithin, (hd.continuousAt.eventually_ne dz).filter_mono
      nhdsWithin_le_nhds] with t et ht hn
    exact ⟨by rw [et]; unfold d x U; ring, sub_ne_zero.mpr ht, hn⟩
  have hm := (recovery IInf p 1 a u (v a) hs hb hu eu.self_of_nhds).1
  refine ⟨⟨hb,hm,?_⟩,?_,?_⟩
  · have ht : Tendsto (fun t => (t,u t)) (𝓝 a) (𝓝 (a,0)) := by
      simpa [h0] using (continuousAt_id (x := a)).prodMk_nhds hu.continuousAt
    filter_upwards [en, (ht.eventually hG).filter_mono nhdsWithin_le_nhds,
      hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      he.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t hn ht hu' hv' he'
    have hn' : u t ≠ 0 := hn.1.symm ▸ mul_ne_zero hn.2.1 hn.2.2
    obtain ⟨hr,hr'⟩ := (ht (v t)).2 hn'
    have ho : ordinary .I t (IInf.Y t (u t)) := by simp [ordinary,base,exceptional]
    refine ⟨ho,(equationChange IInf p 1 t u v hu' hv' ho hn' hr.2.2
      (he'.mono fun _ h => h.1)).2.2.mpr ?_⟩
    rw [he'.self_of_nhds.1,he'.self_of_nhds.2]
    exact hr'
  · rw [show (-2 : WithTop ℤ) = ↑(-2 : ℤ) by norm_num]
    apply (meromorphicOrderAt_eq_int_iff hm).mpr
    refine ⟨fun t => 1/(d t)^2, by fun_prop (disch := simp [dz]), by simp [dz], ?_⟩
    filter_upwards [en] with t ht
    change 1/(u t)^2 = _
    rw [ht.1]
    simp [zpow_neg,mul_pow,mul_comm]
  · rw [hc]
    apply big (g := fun t => (t-a)*x t^2*(3+2*(t-a)^4*x t)/(d t)^2-2*l t)
      (by fun_prop (disch := simp [dz]))
    filter_upwards [en] with t ht
    rw [ht.1]
    exact reciprocal _ _ _ _ _ ht.2.1 rfl ht.2.2

private lemma indicial (n : ℤ) (hg : AnalyticAt ℂ g a)
    (eq : q =ᶠ[𝓝[≠] a] fun t => (t-a)^n*g t)
    {r : ℂ → ℂ} (hr : AnalyticAt ℂ r a)
    (er : ∀ᶠ t in 𝓝[≠] a, deriv (deriv q) t = (t-a)^(n-1-1)*r t) :
    ((n:ℂ)-1)*n*g a = r a := by
  have hd : AnalyticAt ℂ (D a n g) a := by unfold D; fun_prop
  have e : deriv q =ᶠ[𝓝[≠] a] fun t => (t-a)^(n-1)*D a n g t := by
    filter_upwards [eq.nhdsNE_deriv,powerD n hg] with t h ht
    exact h.trans ht.deriv
  have hdd : AnalyticAt ℂ (D a (n-1) (D a n g)) a := by unfold D; fun_prop
  have he := atCenter hdd hr (by
    filter_upwards [e.nhdsNE_deriv,powerD (n-1) hd,er,self_mem_nhdsWithin] with t h ht et hn
    exact mul_left_cancel₀ (zpow_ne_zero _ (sub_ne_zero.mpr hn)) ((h.trans ht.deriv).symm.trans et))
  simpa [D,mul_assoc] using he

private lemma leading (p : Parameters) (h : MeromorphicSolutionAt .I p a q)
    (ho : meromorphicOrderAt q a < 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ f a = 1 ∧
      ∀ᶠ t in 𝓝[≠] a, q t = (t-a)^(-2:ℤ)*f t := by
  have hh : meromorphicOrderAt q a = ↑(-2 : ℤ) := by rw [orderI p h ho]; norm_num
  obtain ⟨f,hf,hz,ef⟩ := (meromorphicOrderAt_eq_int_iff h.2.1).mp hh
  refine ⟨f,hf,?_,ef⟩
  have he := indicial (-2) hf (q := q) ef (r := fun t => 6*f t^2+(t-a)^4*t)
    (by fun_prop) (by
      filter_upwards [ef,h.2.2,self_mem_nhdsWithin] with t et ht hn
      have hw : t-a ≠ 0 := sub_ne_zero.mpr hn
      rw [ht.2,et]
      norm_num [rhs,A,B,C,zpow_neg]
      field_simp)
  norm_num at he
  apply mul_left_cancel₀ hz
  linear_combination -he

/-- For the difference equation the indicial roots are -3 and 4.
Starting with order at least -2, we can divide out six more factors. -/
private lemma compareGerms {b : ℂ → ℂ} (hb : AnalyticAt ℂ b a) (hb0 : b a = 12)
    (he : ∀ᶠ t in 𝓝[≠] a, deriv (deriv q) t = (t-a)^(-2:ℤ)*b t*q t)
    (hg : AnalyticAt ℂ g a) (eg : ∀ᶠ t in 𝓝[≠] a, q t = (t-a)^(-2:ℤ)*g t)
    (n : ℕ) (hn : n ≤ 6) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ ∀ᶠ t in 𝓝[≠] a, q t = (t-a)^((n:ℤ)-2)*f t := by
  induction n with
  | zero => exact ⟨g,hg,by simpa using eg⟩
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := ih (by omega)
    have e := indicial ((n:ℤ)-2) hf (q := q) ef (r := fun t => b t*f t) (hb.mul hf) (by
      filter_upwards [he,ef,self_mem_nhdsWithin] with t ht et hn'
      have hw : t-a ≠ 0 := sub_ne_zero.mpr hn'
      rw [ht,et,show (n:ℤ)-2-1-1 = -2+((n:ℤ)-2) by omega,zpow_add₀ hw]
      ring)
    rw [hb0] at e
    have hz : f a = 0 := by
      have hc : ((((n:ℤ)-2:ℤ):ℂ)-1)*(((n:ℤ)-2:ℤ):ℂ)-12 ≠ 0 := by
        have h5 : n ≤ 5 := by omega
        interval_cases n <;> norm_num
      apply (mul_eq_zero.mp _).resolve_left hc
      rw [sub_mul,e,sub_self]
    obtain ⟨l,hl,el⟩ := splitGerm hf
    refine ⟨l,hl,?_⟩
    filter_upwards [ef,self_mem_nhdsWithin] with t ht ht'
    rw [ht,el t,hz,zero_add,show ((n+1:ℕ):ℤ)-2 = ((n:ℤ)-2)+1 by omega,
      zpow_add_one₀ (sub_ne_zero.mpr ht'),mul_assoc]

theorem poleData : Spec.poleData := by
  intro p a q h ho
  obtain ⟨u,v,_,_,_,_,_,_,h₀,ho₀,hp⟩ := realizePole p a 0
  let y := fun t => 1/(u t)^2
  obtain ⟨f,hf,h1,ef⟩ := leading p h ho
  obtain ⟨g,hg,h2,eg⟩ := leading p (q := y) h₀ (by
    rw [ho₀, show (-2 : WithTop ℤ) = ↑(-2 : ℤ) by norm_num, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    decide)
  have ed : deriv (q-y) =ᶠ[𝓝[≠] a] deriv q - deriv y := by
    filter_upwards [h.2.1.eventually_analyticAt,h₀.2.1.eventually_analyticAt] with t ht hy
    exact (ht.differentiableAt.hasDerivAt.sub hy.differentiableAt.hasDerivAt).deriv
  obtain ⟨l,hl,el⟩ := compareGerms (q := q-y) (b := fun t => 6*(f t+g t))
    (by fun_prop) (by rw [h1,h2]; norm_num) (by
      filter_upwards [ed.nhdsNE_deriv, h.2.1.eventually_analyticAt,h₀.2.1.eventually_analyticAt,
        h.2.2,h₀.2.2,ef,eg] with t et ht hy eq ey ft gt
      have hy' : AnalyticAt ℂ y t := hy
      have ey' : deriv (deriv y) t = rhs .I p t (y t) (deriv y t) := ey.2
      rw [et,(ht.deriv.differentiableAt.hasDerivAt.sub hy'.deriv.differentiableAt.hasDerivAt).deriv,
        eq.2,ey',Pi.sub_apply,ft,gt]
      simp only [rhs,A,B,C]
      ring) (hf.sub hg) (by
        filter_upwards [ef,eg] with t ht hy
        simp only [Pi.sub_apply,ht,hy,mul_sub]) 6 le_rfl
  obtain ⟨m,hm,em⟩ := splitGerm hl
  refine ⟨l a,?_⟩
  have hh : (fun t => q t-y t-l a*(t-a)^4) =O[𝓝[≠] a] (fun t => (t-a)^5) := by
    apply big hm
    filter_upwards [el] with t ht
    change q t-y t = (t-a)^((6:ℤ)-2)*l t at ht
    rw [ht,em t]
    norm_num
    ring
  unfold PoleExpansion at *
  refine (hh.add hp).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun t => by dsimp [y]; ring

end JointExpansions.AN14.Painleve
