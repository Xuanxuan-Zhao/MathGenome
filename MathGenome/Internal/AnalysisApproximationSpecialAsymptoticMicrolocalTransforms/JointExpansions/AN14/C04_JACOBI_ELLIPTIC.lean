import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_ELLIPTIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiDivisors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EvenDivisorRoot
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open Set Filter Complex D12Complex.Ch22 D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue halfPeriod)
open scoped Topology Classical
namespace JointExpansions.AN14
open Legendre Jacobi

private lemma propagate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hv : AnalyticOnNhd ℝ V univ)
    {f g : ℝ → E} (hf : ∀ x, AnalyticAt ℝ f x)
    (hg : ∀ x, HasDerivAt g (V (g x)) x)
    {a : ℝ} (ha : f =ᶠ[𝓝 a] g) : f = g := by
  have he : deriv f = V ∘ f := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := a)
      (fun x _ => (hf x).deriv) (fun x _ => (hv _ trivial).comp (hf x))
    filter_upwards [ha.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq, (hg x).deriv, Function.comp_apply, hx.eq_of_nhds]
  have hd (x : ℝ) : HasDerivAt f (V (f x)) x := by
    change HasDerivAt f ((V ∘ f) x) x
    rw [← he]
    exact (hf x).differentiableAt.hasDerivAt
  have hc : IsClopen {x | f x = g x} := by
    refine ⟨isClosed_eq
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt), isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    change f x = g x at hx
    obtain ⟨k,s,hs,hk⟩ := ((hv (f x) trivial).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s)
      (Eventually.of_forall fun _ => hk)
      ((Eventually.of_forall hd).and ((hd x).continuousAt.eventually hs))
      ((Eventually.of_forall hg).and ((hg x).continuousAt.eventually (hx ▸ hs))) hx
  funext x
  exact show x ∈ {t | f t = g t} from (hc.eq_univ ⟨a, ha.eq_of_nhds⟩).symm ▸ mem_univ x

private lemma offPole {a b : ℝ} (hb : 0 < b) (x : ℝ) :
    projection (2*a) (2*I*b) x ≠
      projection (2*a) (2*I*b) (halfPeriod (2*a) (2*I*b) 1) := by
  intro h
  obtain ⟨j,n,he⟩ := (LatticeGeometry.mem_lattice _ _ _).mp ((projection_eq_iff _ _).mp h)
  have eq := congrArg Complex.im he
  change ((j : ℂ) * (2*a) + (n : ℂ) * (2*I*b)).im =
    ((x : ℂ) - 2*I*b/2).im at eq
  simp at eq
  have kn : (2:ℝ)*n = -1 := mul_right_cancel₀ hb.ne' (by linarith)
  have : 2*n = -1 := by exact_mod_cast kn
  omega

private lemma chooseRoot {a b t : ℝ} (hb : 0 < b)
    {s : Torus (2*a) (2*I*b)} {f : ℂ → ℂ} {g : ℝ → ℝ}
    (data : Meromorphic f ∧ ∀ z, meromorphicOrderAt f z =
      if projection (2*a) (2*I*b) z =
        projection (2*a) (2*I*b) (halfPeriod (2*a) (2*I*b) 1) then -2
      else if projection (2*a) (2*I*b) z = s then 2 else 0)
    (ht : AnalyticAt ℂ f t) (hc : ContinuousAt g t) (hn : g t ≠ 0)
    (he : ∀ᶠ x in 𝓝 t, (g x : ℂ)^2 = f x) :
    ∃ r : ℂ → ℂ, Meromorphic r ∧ (∀ x : ℝ, AnalyticAt ℂ r x) ∧
      (∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, r w ^ 2 = f w) ∧
      ∀ᶠ x : ℝ in 𝓝 t, r x = (g x : ℂ) := by
  have even : ∀ z, ∃ j : ℤ, meromorphicOrderAt f z = ↑(2*j) := by
    intro z
    rw [data.2]
    split
    · exact ⟨-1, by norm_num⟩
    split
    · exact ⟨1, by norm_num⟩
    exact ⟨0, by norm_num⟩
  have nz := ofReal_ne_zero.mpr hn
  obtain ⟨p,hp,hp2,hpt,hv⟩ := evenDivisorRoot f data.1 even t (g t) ht
    (he.self_of_nhds ▸ pow_ne_zero 2 nz) he.self_of_nhds
  let r := toMeromorphicNFOn p univ
  have nf (z : ℂ) : MeromorphicNFAt r z := meromorphicNFOn_toMeromorphicNFOn p univ (mem_univ z)
  have eq (z : ℂ) : r =ᶠ[𝓝[≠] z] p :=
    hp.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have sqr (z : ℂ) : r ^ 2 =ᶠ[𝓝[≠] z] f := by
    filter_upwards [eq z] with w hw
    rw [Pi.pow_apply, hw, hp2]
  have reg (x : ℝ) : AnalyticAt ℂ r x := by
    apply (nf x).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    have h : 0 ≤ meromorphicOrderAt (r ^ 2) (x : ℂ) := by
      rw [meromorphicOrderAt_congr (sqr x), data.2, ite_eq_right (offPole hb x)]
      split <;> norm_num
    rw [meromorphicOrderAt_pow (nf x).meromorphicAt] at h
    cases e : meromorphicOrderAt r (x : ℂ) with
    | top => exact le_top
    | coe n =>
      rw [e] at h
      have k : (0 : ℤ) ≤ 2*n := WithTop.coe_le_coe.mp (by rw [WithTop.coe_mul]; exact h)
      exact WithTop.coe_le_coe.mpr (show (0:ℤ) ≤ n by omega)
  refine ⟨r, fun z => (nf z).meromorphicAt, reg, sqr, ?_⟩
  have near := ((nf t).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hpt.meromorphicNFAt).mp (eq t)
  have ne : p t ≠ -(g t : ℂ) := by
    rw [hv]
    intro h
    exact mul_ne_zero two_ne_zero nz (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)
  have h1 : ContinuousAt (fun x : ℝ => p x) t := hpt.continuousAt.comp continuous_ofReal.continuousAt
  have h2 : ContinuousAt (fun x => -(g x : ℂ)) t := (continuous_ofReal.continuousAt.comp hc).neg
  filter_upwards [he, (continuous_ofReal.tendsto t).eventually near,
    (h1.ne_iff_eventually_ne h2).mp ne] with x hx hp' hn'
  rw [hp']
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((hp2 x).trans hx.symm)).resolve_right hn'

private lemma agreeReal {m t : ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    {S C D : ℂ → ℂ} (hs : ∀ x : ℝ, AnalyticAt ℂ S x)
    (hc : ∀ x : ℝ, AnalyticAt ℂ C x) (hd : ∀ x : ℝ, AnalyticAt ℂ D x)
    (es : ∀ᶠ x : ℝ in 𝓝 t, S x = (sn m x : ℂ))
    (ec : ∀ᶠ x : ℝ in 𝓝 t, C x = (cn m x : ℂ))
    (ed : ∀ᶠ x : ℝ in 𝓝 t, D x = (dn m x : ℂ)) :
    ∀ x : ℝ, S x = (sn m x : ℂ) ∧ C x = (cn m x : ℂ) ∧ D x = (dn m x : ℂ) := by
  let V : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun p =>
    (p.2.1 * p.2.2, -p.1 * p.2.2, -m * p.1 * p.2.1)
  have hv : AnalyticOnNhd ℝ V univ := by
    intro p _
    have s := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).analyticAt p
    have q := (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).analyticAt p
    have c := ((ContinuousLinearMap.fst ℝ ℂ ℂ).analyticAt _).comp q
    have d := ((ContinuousLinearMap.snd ℝ ℂ ℂ).analyticAt _).comp q
    exact (c.mul d).prod ((s.neg.mul d).prod
      (((analyticAt_const (v := -(m:ℂ))).mul s).mul c))
  let f := fun x : ℝ => (S x, C x, D x)
  let g := fun x : ℝ => ((sn m x : ℂ), (cn m x : ℂ), (dn m x : ℂ))
  have hf (x : ℝ) : AnalyticAt ℝ f x :=
    (((hs x).prod ((hc x).prod (hd x))).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt x)
  have hg (x : ℝ) : HasDerivAt g (V (g x)) x := by
    obtain ⟨_,_,_,ds,dc,dd,_⟩ := (realInversion m hm.1 hm.2).2.2.2.2.2 x
    simpa only [ofReal_mul, ofReal_neg] using!
      ds.ofReal_comp.prodMk (dc.ofReal_comp.prodMk dd.ofReal_comp)
  have h : f = g := propagate hv hf hg (a := t) (by
    filter_upwards [es,ec,ed] with x h1 h2 h3
    simp [f,g,h1,h2,h3])
  intro x
  simpa only [f,g,Prod.mk.injEq] using congrFun h x

private lemma initialSquares {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    let a := K m
    let b := K (1-m)
    let P := weierstrassP (2*a) (2*I*b)
    let E := branchValue (2*a) (2*I*b)
    ∀ x ∈ Ioo 0 a, sn m x ≠ 0 ∧
      (sn m x : ℂ)^2 = 1 / (P x - E 1) ∧
      (cn m x : ℂ)^2 = (P x - E 0) / (P x - E 1) ∧
      (dn m x : ℂ)^2 = (P x - E 2) / (P x - E 1) := by
  let a := K m
  let b := K (1-m)
  let P := weierstrassP (2*a) (2*I*b)
  let E := branchValue (2*a) (2*I*b)
  let e := fun i => (E i).re
  let X := fun x : ℝ => (P x).re
  let d := Real.sqrt (e 0 - e 1)
  obtain ⟨ha,hb,hm',hd⟩ := rectangleNormalization.2 m hm
  change (e 2 - e 1) / d^2 = m at hm'
  change d = 1 at hd
  obtain ⟨h0,_,_,er,ho,hl,rx,_,sx,_⟩ := rectangleOrder a b ha hb
  have dif : e 0 - e 1 = 1 := by
    have h : d ^ 2 = e 0 - e 1 := Real.sq_sqrt (sub_nonneg.mpr (hl.trans ho).le)
    rw [← h, hd, one_pow]
  intro _ _ _ _ x hx
  have hx' : x ∈ Ioc 0 a := ⟨hx.1,hx.2.le⟩
  have pos : 0 < X x - e 1 := by
    have lt : e 0 < X x := by
      change (E 0).re < X x
      rw [show E 0 = P a from h0]
      exact sx hx' ⟨ha,le_rfl⟩ hx.2
    exact sub_pos.mpr ((hl.trans ho).trans lt)
  have h := (rectanglePeriods a b ha hb).2.2.2.2.1 x hx'
  change d / Real.sqrt (X x - e 1) = sn ((e 2 - e 1) / d^2) (d*x) at h
  rw [hm', hd, one_mul] at h
  rw [hd, one_pow, div_one] at hm'
  have s : sn m x ^ 2 = 1 / (X x - e 1) := by
    rw [← h, div_pow, one_pow, Real.sq_sqrt pos.le]
  obtain ⟨_,c,r,_⟩ := (realInversion m hm.1 hm.2).2.2.2.2.2 x
  rw [s] at c r
  have ce : cn m x ^ 2 = (X x - e 0) / (X x - e 1) := by
    field_simp at c ⊢
    linarith
  have de : dn m x ^ 2 = (X x - e 2) / (X x - e 1) := by
    field_simp at r ⊢
    linarith
  refine ⟨h ▸ (one_div_pos.mpr (Real.sqrt_pos.mpr pos)).ne', ?_, ?_, ?_⟩
  · simpa only [X,e,ofReal_pow,ofReal_div,ofReal_sub,ofReal_one,rx,er,P,E] using congrArg ofReal s
  · simpa only [X,e,ofReal_pow,ofReal_div,ofReal_sub,rx,er,P,E] using congrArg ofReal ce
  · simpa only [X,e,ofReal_pow,ofReal_div,ofReal_sub,rx,er,P,E] using congrArg ofReal de

theorem jacobiElliptic : Specs.JointExpansions.AN14.jacobiElliptic := by
  refine ⟨rectangleOrder, rectanglePeriods, ?_⟩
  intro m hm
  let a := K m
  let b := K (1-m)
  obtain ⟨ha,hb,_⟩ := rectangleNormalization.2 m hm
  change 0 < a at ha
  change 0 < b at hb
  obtain ⟨hs,hc,hd⟩ := jacobiDivisors m hm
  obtain ⟨_,_,_,hz,_,dr⟩ := realInversion m hm.1 hm.2
  have lim : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt hx)
  have cn0 := (dr 0).2.2.2.2.1.continuousAt.eventually_ne
    (show cn m 0 ≠ 0 by rw [hz.2.1]; exact one_ne_zero)
  have dn0 := (dr 0).2.2.2.2.2.1.continuousAt.eventually_ne
    (show dn m 0 ≠ 0 by rw [hz.2.2]; exact one_ne_zero)
  have seg : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 a :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,ct,dt,as',ac',ad'⟩ := (seg.and
    ((cn0.filter_mono nhdsWithin_le_nhds).and ((dn0.filter_mono nhdsWithin_le_nhds).and
    ((lim.eventually (hs.1 0).eventually_analyticAt).and
    ((lim.eventually (hc.1 0).eventually_analyticAt).and
    (lim.eventually (hd.1 0).eventually_analyticAt)))))).exists
  have near := eventually_of_mem (isOpen_Ioo.mem_nhds ht) (initialSquares hm)
  obtain ⟨_,_,_,ds,dc,dd,_⟩ := dr t
  obtain ⟨S,ms,rs,ss,es⟩ := chooseRoot (a := a) hb hs as' ds.continuousAt
    (initialSquares hm t ht).1 (near.mono fun _ h => h.2.1)
  obtain ⟨C,mc,rc,sc,ec⟩ := chooseRoot (a := a) hb hc ac' dc.continuousAt
    ct (near.mono fun _ h => h.2.2.1)
  obtain ⟨D,md,rd,sd,ed⟩ := chooseRoot (a := a) hb hd ad' dd.continuousAt
    dt (near.mono fun _ h => h.2.2.2)
  have eq := agreeReal hm rs rc rd es ec ed
  exact ⟨S,C,D,⟨ms,fun x => ⟨rs x,(eq x).1⟩,ss⟩,
    ⟨mc,fun x => ⟨rc x,(eq x).2.1⟩,sc⟩,md,fun x => ⟨rd x,(eq x).2.2⟩,sd⟩

end JointExpansions.AN14
