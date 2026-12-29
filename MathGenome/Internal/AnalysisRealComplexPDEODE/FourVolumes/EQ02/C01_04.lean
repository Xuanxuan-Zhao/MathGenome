import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Slope
import Mathlib.Tactic.LinearCombination

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Exact
open ExactSpec

private theorem decompose (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L x = x.1 * L (1,0) + x.2 * L (0,1) := by
  have h : x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) = x := by ext <;> simp
  simpa only [map_add, map_smul, smul_eq_mul] using congrArg L h.symm

theorem exactness : ExactSpec.exactness := by
  intro U P Q ho hc hp hq
  have d (z) (hz : z ∈ U) :=
    ((((hp.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hz)).hasFDerivAt.smul
      (hasFDerivAt_const (ContinuousLinearMap.fst ℝ ℝ ℝ) z)).add
    (((hq.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hz)).hasFDerivAt.smul
      (hasFDerivAt_const (ContinuousLinearMap.snd ℝ ℝ ℝ) z)))
  have D (z) (hz : z ∈ U) : DifferentiableAt ℝ (form P Q) z :=
    (d z hz).differentiableAt
  have ev (z) (hz : z ∈ U) (v w : Plane) :
      fderiv ℝ (form P Q) z v w =
      fderiv ℝ P z v * w.1 + fderiv ℝ Q z v * w.2 := by
    unfold form
    erw [(d z hz).fderiv]
    simp
  constructor
  · rintro ⟨F,hF⟩ z hz
    have h : ∀ᶠ y in 𝓝 z, HasFDerivAt F (form P Q y) y :=
      (ho.eventually_mem hz).mono (fun y hy => hF y hy)
    simpa [ev z hz] using second_derivative_symmetric_of_eventually h
      (D z hz).hasFDerivAt (0,1) (1,0)
  · intro h
    apply hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
      (show DifferentiableOn ℝ (form P Q) U from fun z hz => (D z hz).differentiableWithinAt)
    intro z hz v w
    rw [ev z hz, ev z hz, decompose _ v, decompose (fderiv ℝ Q z) v,
      decompose (fderiv ℝ P z) w, decompose (fderiv ℝ Q z) w, h z hz]
    ring

theorem conservation : ExactSpec.conservation := by
  intro U P Q F I x v hF hI hg hx
  have hc := convex_iff_ordConnected.mpr hI.1
  have hu := uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hI.2)
  let f := fun t => F (t,x t)
  have d (t) (ht : t ∈ I) : HasDerivWithinAt f (P (t,x t) + Q (t,x t) * v t) I t := by
    have h := ((hasDerivAt_id' t).hasDerivWithinAt.prodMk (hx t ht))
    simpa [form, Function.comp_def, f] using (hF _ (hg t ht)).comp_hasDerivWithinAt t h
  constructor
  · intro h
    obtain ⟨s,hs⟩ := hI.2.nonempty
    refine ⟨f s, fun t ht => hc.is_const_of_fderivWithin_eq_zero
      (show DifferentiableOn ℝ f I from fun u hu' => (d u hu').differentiableWithinAt) ?_ ht hs⟩
    intro u hu'
    rw [(d u hu').hasFDerivWithinAt.fderivWithin (hu u hu'), h u hu']
    ext
    simp
  · rintro ⟨c,hc'⟩ t ht
    have h : HasDerivWithinAt f 0 I t :=
      (hasDerivWithinAt_const t I c).congr hc' (hc' t ht)
    exact ((d t ht).derivWithin (hu t ht)).symm.trans (h.derivWithin (hu t ht))

theorem factor : ExactSpec.factor := by
  intro U P Q μ ho hc hp hq hm hn
  refine ⟨?_, exactness U _ _ ho hc (hm.mul hp) (hm.mul hq)⟩
  intro z hz v
  simp only [Pi.mul_apply, mul_assoc, ← mul_add, mul_eq_zero, hn z hz, false_or]

theorem exponential : ExactSpec.exponential := by
  intro I J P Q r a oi ci oj cj ha hp hq hr hn he μ
  let A := fun x => ∫ t in a..x, r t
  have d (x) (hx : x ∈ I) : HasDerivAt A (r x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hr.mono ((convex_iff_ordConnected.mp ci).uIcc_subset ha hx)).intervalIntegrable
      (hr.stronglyMeasurableAtFilter oi x hx) (hr.continuousAt (oi.mem_nhds hx))
  have ca : ContDiffOn ℝ 1 A I := by
    rw [contDiffOn_one_iff_derivWithin oi.uniqueDiffOn]
    exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,
      hr.congr fun x hx => (d x hx).hasDerivWithinAt.derivWithin (oi.uniqueDiffOn x hx)⟩
  have cm : ContDiffOn ℝ 1 μ (I ×ˢ J) :=
    ca.exp.comp contDiffOn_fst (fun _ hz => hz.1)
  have nz : ∀ z ∈ I ×ˢ J, μ z ≠ 0 := fun _ _ => Real.exp_ne_zero _
  have ho := oi.prod oj
  have cl : ClosedForm (I ×ˢ J) (μ * P) (μ * Q) := by
    intro z hz
    have dm : HasFDerivAt μ ((μ z * r z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (d z.1 hz.1).exp.comp_hasFDerivAt z hasFDerivAt_fst
    rw [(dm.mul ((hp.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hz)).hasFDerivAt).fderiv,
      (dm.mul ((hq.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hz)).hasFDerivAt).fderiv]
    simp
    linear_combination μ z * ((div_eq_iff (hn z hz)).mp (he z hz))
  exact ⟨cm, nz, cl, (factor _ P Q μ ho (ci.prod cj) hp hq cm nz).2.mpr cl⟩

private theorem levelDeriv {U : Set Plane} {P Q F : ExactSpec.Field}
    (ho : IsOpen U) (hp : ContDiffOn ℝ 1 P U) (hq : ContDiffOn ℝ 1 Q U)
    (hF : Potential U P Q F) (g : ℝ → ℝ) (t : ℝ) (hz : (t,g t) ∈ U)
    (hn : Q (t,g t) ≠ 0) (hg : ContinuousAt g t)
    (hc : ∀ᶠ s in 𝓝 t, F (s,g s) = F (t,g t)) :
    HasDerivAt g (-P (t,g t) / Q (t,g t)) t := by
  let z := (t,g t)
  have ds : HasStrictFDerivAt F (form P Q z) z := by
    apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((ho.eventually_mem hz).mono (fun y hy => hF y hy))
    exact ((hp.continuousOn.continuousAt (ho.mem_nhds hz)).smul continuousAt_const).add
      ((hq.continuousOn.continuousAt (ho.mem_nhds hz)).smul continuousAt_const)
  have inv : (form P Q z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (Q z) hn).toContinuousLinearEquiv, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change Q z * x = form P Q z (0,x)
    simp [form]
  have eg : g =ᶠ[𝓝 t] ds.implicitFunctionOfProdDomain inv := by
    have ht : Tendsto (fun s => (s,g s)) (𝓝 t) (𝓝 z) := continuousAt_id.prodMk_nhds hg
    filter_upwards [ht.eventually (ds.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv),
      hc] with s hs he using (hs.mp he).symm
  obtain ⟨v,hv⟩ : ∃ v, HasDerivAt g v t :=
    ⟨_, (ds.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).hasFDerivAt.hasDerivAt.congr_of_eventuallyEq eg⟩
  have h := (hF _ hz).comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hv)
  have h0 : form P Q z (1,v) = 0 :=
    h.unique ((hasDerivAt_const t (F z)).congr_of_eventuallyEq hc)
  have e : P z + Q z * v = 0 := by simpa [form] using h0
  have eq : v = -P z / Q z := by
    rw [eq_div_iff hn, mul_comm]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  exact eq ▸ hv

theorem levelGraph : ExactSpec.levelGraph := by
  intro U P Q F p ho hp hq hF hu hn
  let R := fun z : Plane × ℝ => (z.1.1,z.2)
  let G := fun z => F (R z) - F p
  have cr : Continuous R := continuous_fst.fst.prodMk continuous_snd
  have h : ∀ᶠ z in 𝓝 (p,p.2), ContinuousAt G z ∧ ContinuousAt (Q ∘ R) z ∧
      HasDerivAt (fun w => G (z.1,w)) (Q (R z)) z.2 := by
    filter_upwards [cr.continuousAt.preimage_mem_nhds (ho.mem_nhds
      (show R (p,p.2) ∈ U from hu))] with z hz
    have df := hF (R z) hz
    refine ⟨(df.continuousAt.comp cr.continuousAt).sub continuousAt_const,
      (hq.continuousOn.continuousAt (ho.mem_nhds hz)).comp cr.continuousAt, ?_⟩
    have d := (hasDerivAt_const z.2 z.1.1).prodMk (hasDerivAt_id' z.2)
    simpa [G, R, form, Function.comp_def] using (df.comp_hasDerivAt z.2 d).sub_const (F p)
  obtain ⟨V,a,b,k,ov,hv,hab,hk,ck,root⟩ :=
    Slope.localSlope G (Q ∘ R) p p.2 (sub_self _) hn h
  let l := fun t : ℝ => (t,p.2)
  let g := k ∘ l
  have cl : Continuous l := continuous_id.prodMk continuous_const
  have ev : ∀ᶠ t in 𝓝 p.1, ContinuousAt g t ∧ F (t,g t) = F p := by
    filter_upwards [cl.continuousAt.preimage_mem_nhds (ov.mem_nhds
      (show l p.1 ∈ V from hv))] with t ht
    obtain ⟨hi,he⟩ := root (l t) ht
    exact ⟨(ck.continuousAt (ov.mem_nhds ht)).comp cl.continuousAt,
      sub_eq_zero.mp ((he _ (Ioo_subset_Icc_self hi)).mpr rfl)⟩
  refine ⟨g,hk,?_,?_⟩
  · have cp : Continuous (fun z : Plane => l z.1) := cl.comp continuous_fst
    filter_upwards [cp.continuousAt.preimage_mem_nhds (ov.mem_nhds
      (show l p.1 ∈ V from hv)), (continuous_snd.continuousAt (x := p)).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hab)] with z hz hw
    exact sub_eq_zero.symm.trans ((root _ hz).2 _ (Ioo_subset_Icc_self hw))
  · have tg : Tendsto (fun t => (t,g t)) (𝓝 p.1) (𝓝 p) := by
      have c : ContinuousAt (fun t => (t,g t)) p.1 := continuousAt_id.prodMk ev.self_of_nhds.1
      simpa only [show g p.1 = p.2 from hk, Prod.mk.eta] using c.tendsto
    filter_upwards [tg.eventually (ho.eventually_mem hu),
      tg.eventually ((hq.continuousOn.continuousAt (ho.mem_nhds hu)).eventually_ne hn),
      eventually_eventually_nhds.mpr ev] with t ht hn' he
    obtain ⟨cg,eg⟩ := he.self_of_nhds
    exact ⟨ht,hn',eg,levelDeriv ho hp hq hF g t ht hn' cg
      (he.mono fun s hs => hs.2.trans eg.symm)⟩

end FourVolumes.EQ02.Exact
