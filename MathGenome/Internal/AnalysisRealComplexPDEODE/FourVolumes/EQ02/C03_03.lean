import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StartDerivative
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Batteries.Tactic.OpenPrivate
noncomputable section
open Set Filter D13Unified ContinuousLinearMap
open scoped Topology
namespace FourVolumes.EQ02.C03_03
universe u v
open private sliceUnique from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem combine {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {z : X × Y} (f : X → Y → Z) (a : X × Y → X →L[ℝ] Z) (b : X × Y → Y →L[ℝ] Z)
    (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (da : ∀ᶠ q in 𝓝 z, HasFDerivAt (fun x => f x q.2) (a q) q.1)
    (db : ∀ᶠ q in 𝓝 z, HasFDerivAt (f q.1) (b q) q.2) :
    HasFDerivAt (fun q : X × Y => f q.1 q.2) ((a z).coprod (b z)) z :=
  (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := fun x y => a (x,y))
    (f₂ := fun x y => b (x,y)) da db ha hb).hasFDerivAt

private theorem co {T X Y Z : Type*} [TopologicalSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : T}
    {a : T → X →L[ℝ] Z} {b : T → Y →L[ℝ] Z}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) :
    ContinuousAt (fun q => (a q).coprod (b q)) z :=
  (ha.clm_comp (continuousAt_const (y := fst ℝ X Y))).add
    (hb.clm_comp (continuousAt_const (y := snd ℝ X Y)))

variable (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E)
  (B : (ℝ × E) × P → P →L[ℝ] E)

private def proj (z : (ℝ × E × P) × ℝ) := ((z.1.1,z.1.2.1),z.1.2.2)

private def aug : ParameterODE (E × P) ℝ where
  domain := proj ⁻¹' F.domain
  isOpen_domain := F.isOpen_domain.preimage (by unfold proj; fun_prop)
  field z := (F.field ⟨proj z.val,z.property⟩,0)
  continuous_field := (F.continuous_field.comp (Continuous.subtype_mk
    (show Continuous (fun z : ↥(proj ⁻¹' F.domain : Set ((ℝ × E × P) × ℝ)) => proj z.val)
      by unfold proj; fun_prop) _)).prodMk continuous_const

private def block (z : (ℝ × E × P) × ℝ) :=
  ((D (proj z)).coprod (B (proj z))).prod (0 : E × P →L[ℝ] P)

private lemma ev (t : ℝ) (x : E) (p : P) (r : ℝ) (h : ((t,x),p) ∈ F.domain) :
    (aug F).eval t (x,p) r = (F.eval t x p,0) := by
  rw [Canonical.parameter_eval_mem (aug F) t (x,p) r h, Canonical.parameter_eval_mem F _ _ _ h]
  rfl

variable (hc : ContinuousOn D F.domain)
  (hd : ∀ z ∈ F.domain, HasFDerivAt (fun x => F.eval z.1.1 x z.2) (D z) z.1.2)
  (bc : ContinuousOn B F.domain)
  (bd : ∀ z ∈ F.domain, HasFDerivAt (F.eval z.1.1 z.1.2) (B z) z.2)
include hc hd bc bd in
private lemma blocks :
    ContinuousOn (block D B) (aug F).domain ∧
    ∀ z ∈ (aug F).domain, HasFDerivAt (fun y => (aug F).eval z.1.1 y z.2)
      (block D B z) z.1.2 := by
  constructor
  · intro z hz
    have cp : ContinuousAt (@proj E P) z := by unfold proj; fun_prop
    have c := co (((hc _ hz).continuousAt (F.isOpen_domain.mem_nhds hz)).comp cp)
      (((bc _ hz).continuousAt (F.isOpen_domain.mem_nhds hz)).comp cp)
    exact ((continuousAt_const (y := inl ℝ E P)).clm_comp c).continuousWithinAt
  · rintro ⟨⟨t,x,p⟩,r⟩ hz
    let g := fun y : E × P => ((t,y.1),y.2)
    have cg : ContinuousAt g (x,p) := by unfold g; fun_prop
    change g (x,p) ∈ F.domain at hz
    have near := cg.eventually (F.isOpen_domain.eventually_mem hz)
    have d := combine (F.eval t) (D ∘ g) (B ∘ g)
      (((hc _ hz).continuousAt (F.isOpen_domain.mem_nhds hz)).comp cg)
      (((bc _ hz).continuousAt (F.isOpen_domain.mem_nhds hz)).comp cg)
      (near.mono fun _ h => hd _ h) (near.mono fun _ h => bd _ h)
    exact (d.prodMk (hasFDerivAt_const (0 : P) (x,p))).congr_of_eventuallyEq
      (near.mono fun y h => ev F t y.1 y.2 r h)

omit [FiniteDimensional ℝ P] in
private lemma fieldCont : ContinuousOn (fun z : (ℝ × E) × P =>
    F.eval z.1.1 z.1.2 z.2) F.domain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact F.continuous_field.congr fun z => (Canonical.parameter_eval_mem F _ _ _ z.property).symm

-- Extend the lifted IVP by maximality. Only inclusion of the original lifespan is needed.
private lemma liftCurve (hl : LocalStateLipschitz F.domain F.eval)
    (ha : LocalStateLipschitz (aug F).domain (aug F).eval)
    {t s : ℝ} {x : E} {p : P} (h : (t,((s,x),p)) ∈ solutionDomain F) :
    (t,((s,(x,p)),0)) ∈ solutionDomain (aug F) ∧
    solutionValue (aug F) t s (x,p) 0 = (solutionValue F t s x p,p) := by
  let y := F.solutionCurve s x p
  let I := lifespan F s x p
  have hs : ((s,(x,p)),(0:ℝ)) ∈ (aug F).domain := h.1
  obtain ⟨⟨⟨hi,hg,cy,cv,dy⟩,_⟩,⟨hs',e⟩,_⟩ :=
    (C02_07.openDomain F hl).2.2.2.2 s x p h.1
  obtain ⟨_,_,_,_,_,_,extend,_,_⟩ :=
    Canonical.parameter_canonical (aug F) s (x,p) 0 (sliceUnique _ ha _) hs
  have ivp : ClassicalIVP (DomainSlice (aug F).domain 0) (FieldSlice (aug F).eval 0)
      I (fun r => (y r,p)) s (x,p) := by
    refine ⟨⟨hi,hg,cy.prodMk continuousOn_const,?_,?_⟩,hs',Prod.ext e rfl⟩
    · exact (cv.prodMk (continuousOn_const (c := (0:P)))).congr
        (fun r hr => ev F r (y r) p 0 (hg r hr))
    · intro r hr
      change HasDerivWithinAt _ ((aug F).eval r (y r,p) 0) _ _
      rw [ev F _ _ _ _ (hg r hr)]
      exact (dy r hr).prodMk (hasDerivWithinAt_const r I p)
  have ext := extend _ _ ivp
  have ht : (t,((s,(x,p)),0)) ∈ solutionDomain (aug F) := ⟨hs,ext.1 h.2⟩
  refine ⟨ht,?_⟩
  rw [(Canonical.parameter_eval _ _ _ _ _ ht).1,(Canonical.parameter_eval _ _ _ _ _ h).1]
  exact ext.2 h.2

theorem exampleTime : Specs.FourVolumes.EQ02.C03_03.exampleTime := by
  intro ξ s t
  refine ⟨by simp,?_,?_,fun hs ht => by rw [abs_neg,abs_of_pos hs,abs_of_pos (hs.trans ht)]; exact ht⟩
  · convert ((((hasDerivAt_id' t).pow 2).sub_const (s^2)).div_const 2).const_add ξ using 1
    ring
  · convert ((((hasDerivAt_id' s).pow 2).const_sub (t^2)).div_const 2).const_add ξ using 1
    ring

private def param (z : ℝ × ((ℝ × E) × P)) :=
  fderiv ℝ (solutionValue F z.1 z.2.1.1 z.2.1.2) z.2.2

include hc hd bc bd in
private lemma paramVariation :
    ContinuousOn (param F) (solutionDomain F) ∧
    ∀ s x p, ((s,x),p) ∈ F.domain →
      let Z := fun t => param F (t,((s,x),p))
      Z s = 0 ∧ ∀ t ∈ lifespan F s x p,
        HasFDerivAt (solutionValue F t s x) (Z t) p ∧
        HasDerivAt Z ((D ((t,F.solutionCurve s x p t),p)).comp (Z t) +
          B ((t,F.solutionCurve s x p t),p)) t := by
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain (fieldCont F) D hc hd
  have ho := (C02_07.openDomain F hl).1
  obtain ⟨ca,da⟩ := blocks F D B hc hd bc bd
  have ha := C01_05.derivativeBound _ _ (aug F).isOpen_domain (fieldCont _) _ ca da
  obtain ⟨cy,dy⟩ := stateVariation (aug F) _ ca da
  let j := inr ℝ E P
  let k := fst ℝ E P
  let m := fun z : ℝ × ((ℝ × E) × P) => (z.1,((z.2.1.1,(z.2.1.2,z.2.2)),(0:ℝ)))
  let W := fun z : ℝ × ((ℝ × E) × P) =>
    (fderiv ℝ (timeMap (aug F) z.1 z.2.1.1 0) (z.2.1.2,z.2.2)).comp j
  have cw : ContinuousOn W (solutionDomain F) :=
    (cy.comp (show Continuous m by unfold m; fun_prop).continuousOn
      (fun _ h => (liftCurve F hl ha h).1)).clm_comp continuousOn_const
  have part (t s : ℝ) (x : E) (p : P) (h : (t,((s,x),p)) ∈ solutionDomain F) :
      HasFDerivAt (fun q => (solutionValue F t s x q,q)) (W (t,((s,x),p))) p := by
    have l := (liftCurve F hl ha h).1
    have d := (dy s (x,p) 0 l.1).2 t l.2
    have i : HasFDerivAt (fun q : P => (x,q)) j p :=
      (hasFDerivAt_const x p).prodMk (hasFDerivAt_id _)
    apply (d.1.comp p i).congr_of_eventuallyEq
    have c : Continuous (fun q : P => (t,((s,x),q))) := by fun_prop
    filter_upwards [c.continuousAt.eventually (ho.eventually_mem h)] with q hq
    exact (liftCurve F hl ha hq).2.symm
  have eq (z) (h : z ∈ solutionDomain F) : param F z = k.comp (W z) :=
    (part _ _ _ _ h).fst.fderiv
  refine ⟨(continuousOn_const.clm_comp cw).congr eq,?_⟩
  intro s x p hs Z
  have si := ((C02_07.openDomain F hl).2.2.2.2 s x p hs).2.1.1
  have hs' : ((s,(x,p)),(0:ℝ)) ∈ (aug F).domain := hs
  refine ⟨?_,?_⟩
  · change param F _ = _
    rw [eq (s,((s,x),p)) ⟨hs,si⟩]
    unfold W
    dsimp only
    have init : fderiv ℝ (timeMap (aug F) s s 0) (x,p) = .id ℝ (E × P) := (dy s (x,p) 0 hs').1
    rw [init]
    rfl
  intro t ht
  have h : (t,((s,x),p)) ∈ solutionDomain F := ⟨hs,ht⟩
  have d := part t s x p h
  refine ⟨d.fst.differentiableAt.hasFDerivAt,?_⟩
  obtain ⟨l,e⟩ := liftCurve F hl ha h
  rw [(Canonical.parameter_eval _ _ _ _ _ l).1,(Canonical.parameter_eval _ _ _ _ _ h).1] at e
  have dz := (dy s (x,p) 0 hs').2 t l.2
  have dw := (hasDerivAt_const t k).clm_comp (dz.2.clm_comp (hasDerivAt_const t j))
  -- The second component of the parameter map is the identity.
  have low := d.snd.unique (hasFDerivAt_id (𝕜 := ℝ) p)
  have near : Z =ᶠ[𝓝 t] fun r => k.comp (W (r,((s,x),p))) := by
    filter_upwards [(F.maximalInterval s x p).isOpen.eventually_mem ht] with r hr
    exact eq (r,((s,x),p)) ⟨hs,hr⟩
  apply HasDerivAt.congr_of_eventuallyEq _ near
  convert dw using 1
  ext q
  have lo : (W (t,((s,x),p)) q).2 = q := DFunLike.congr_fun low q
  change ((D _).comp (param F _) + B _) q = _
  rw [eq _ h,e]
  simp [block,proj,k,W] at lo ⊢
  rw [lo]

private lemma ftc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a b : ℝ} {f g : ℝ → V}
    (h : ∀ r ∈ uIcc a b, HasDerivWithinAt f (g r) (uIcc a b) r)
    (c : ContinuousOn g (uIcc a b)) :
    (∫ r in a..b, g r) = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun r hr => (h r hr).continuousWithinAt) _ c.intervalIntegrable
  intro r hr
  exact ((h r (Ioo_subset_Icc_self hr)).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt

omit [FiniteDimensional ℝ P] in
open D13Unified.Ch06.LinearVolterra in
private lemma integralFormula {I : Set ℝ} (hi : OrdConnected I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (A Y : ℝ → E →L[ℝ] E) (b Z : ℝ → P →L[ℝ] E)
    (ca : ContinuousOn A I) (cb : ContinuousOn b I)
    (ys : Y s = .id ℝ E) (zs : Z s = 0)
    (dy : ∀ r ∈ I, HasDerivAt Y ((A r).comp (Y r)) r)
    (dz : ∀ r ∈ I, HasDerivAt Z ((A r).comp (Z r) + b r) r) :
    ∃ U : ℝ → ℝ → E →L[ℝ] E,
      (∀ r ∈ uIcc s t, U r r = .id ℝ E ∧
        ∀ w ∈ I, HasDerivAt (fun v => U v r) ((A w).comp (U w r)) w) ∧
      Z t = ∫ r in s..t, (U t r).comp (b r) := by
  let _ := FiniteDimensional.complete ℝ E
  let J := uIcc s t
  have sub := hi.uIcc_subset hs ht
  -- W solves W' = -WA. Differentiate WY and WZ to get the inverse and integral.
  let C := fun r => -((compL ℝ E E E).flip (A r))
  have cc : ContinuousOn C J :=
    (((compL ℝ E E E).flip.continuous.comp_continuousOn (ca.mono sub))).neg
  have sj : s ∈ J := left_mem_uIcc
  obtain ⟨W,hw,_⟩ := existence (min s t) (max s t) s C 0 (.id ℝ E) sj cc continuousOn_const
  obtain ⟨cw,ws,dw⟩ := (differential_equivalence _ _ _ _ _ _ _ sj cc continuousOn_const).mp hw
  have dw' (r) (hr : r ∈ J) : HasDerivWithinAt W (-((W r).comp (A r))) J r := by
    have e : HasDerivWithinAt W (C r (W r) + 0) J r := dw r hr
    rw [add_zero] at e
    exact e
  have left (r) (hr : r ∈ J) : (W r).comp (Y r) = .id ℝ E := by
    have su := uIcc_subset_uIcc_left hr
    have d (w) (hw : w ∈ uIcc s r) : HasDerivWithinAt
        (fun q => (W q).comp (Y q)) (0 : E →L[ℝ] E) (uIcc s r) w := by
      convert ((dw' w (su hw)).mono su).clm_comp
        (dy w (sub (su hw))).hasDerivWithinAt using 1
      ext x
      simp
    have e := ftc (g := fun _ => 0) d continuousOn_const
    rw [intervalIntegral.integral_zero,ws,ys] at e
    exact sub_eq_zero.mp e.symm
  have right (r) (hr : r ∈ J) : (Y r).comp (W r) = .id ℝ E := by
    have l : Function.LeftInverse (W r) (Y r) := fun x => DFunLike.congr_fun (left r hr) x
    have sur : Function.Surjective (Y r) :=
      LinearMap.surjective_of_injective (f := (Y r).toLinearMap) l.injective
    ext x
    obtain ⟨y,rfl⟩ := sur x
    exact congrArg (Y r) (l y)
  refine ⟨fun w r => (Y w).comp (W r), fun r hr => ⟨right r hr,?_⟩,?_⟩
  · intro w hw
    simpa only [comp_zero,add_zero] using!
      (dy w hw).clm_comp (hasDerivAt_const w (W r))
  let G := fun r => (W r).comp (b r)
  have cg : ContinuousOn G J := cw.clm_comp (cb.mono sub)
  have d (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun w => (W w).comp (Z w)) (G r) J r := by
    convert (dw' r hr).clm_comp (dz r (sub hr)).hasDerivWithinAt using 1
    ext x
    simp [G]
  have e := ftc d cg
  change Z t = ∫ r in s..t, (compL ℝ P E E (Y t)) (G r)
  rw [intervalIntegral_comp_comm _ cg.intervalIntegrable,e,zs,comp_zero,sub_zero]
  ext x
  exact (DFunLike.congr_fun (right t right_mem_uIcc) (Z t x)).symm

private abbrev Data (E P : Type*) := ℝ × ((ℝ × E) × P)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma joint {S : Set (Data E P)} (ho : IsOpen S)
    (f : ℝ → ℝ → E → P → E)
    (a b : Data E P → E) (c : Data E P → E →L[ℝ] E) (d : Data E P → P →L[ℝ] E)
    (ca : ContinuousOn a S) (cb : ContinuousOn b S) (cc : ContinuousOn c S)
    (cd : ContinuousOn d S)
    (h : ∀ t s x p, (t,((s,x),p)) ∈ S →
      let z := (t,((s,x),p))
      HasDerivAt (fun r => f r s x p) (a z) t ∧
      HasDerivAt (fun r => f t r x p) (b z) s ∧
      HasFDerivAt (fun y => f t s y p) (c z) x ∧
      HasFDerivAt (f t s x) (d z) p) :
    ContDiffOn ℝ 1 (fun z : Data E P => f z.1 z.2.1.1 z.2.1.2 z.2.2) S ∧
    ∀ t s x p, (t,((s,x),p)) ∈ S →
      HasFDerivAt (fun q : E × P => f t s q.1 q.2)
        ((c (t,((s,x),p))).coprod (d (t,((s,x),p)))) (x,p) := by
  let A := fun z => toSpanSingleton ℝ (a z)
  let B := fun z => toSpanSingleton ℝ (b z)
  let L := fun z => (B z).coprod (c z)
  let M := fun z => (L z).coprod (d z)
  let N := fun z => (A z).coprod (M z)
  have ca' : ContinuousOn A S := (toSpanSingletonLIE ℝ E).continuous.comp_continuousOn ca
  have cb' : ContinuousOn B S := (toSpanSingletonLIE ℝ E).continuous.comp_continuousOn cb
  have cl (z) (hz : z ∈ S) : ContinuousAt L z :=
    co ((cb' z hz).continuousAt (ho.mem_nhds hz)) ((cc z hz).continuousAt (ho.mem_nhds hz))
  have cm (z) (hz : z ∈ S) : ContinuousAt M z :=
    co (cl z hz) ((cd z hz).continuousAt (ho.mem_nhds hz))
  have cn (z) (hz : z ∈ S) : ContinuousAt N z :=
    co ((ca' z hz).continuousAt (ho.mem_nhds hz)) (cm z hz)
  have dl (t s x p) (hz : (t,((s,x),p)) ∈ S) :
      HasFDerivAt (fun q : ℝ × E => f t q.1 q.2 p) (L (t,((s,x),p))) (s,x) := by
    let g := fun q : ℝ × E => (t,(q,p))
    have cg : ContinuousAt g (s,x) := by unfold g; fun_prop
    have ne := cg.eventually (ho.eventually_mem hz)
    exact combine (fun r y => f t r y p) (B ∘ g) (c ∘ g)
      (((cb' _ hz).continuousAt (ho.mem_nhds hz)).comp (f := g) cg)
      (((cc _ hz).continuousAt (ho.mem_nhds hz)).comp (f := g) cg)
      (ne.mono fun q e => (h t q.1 q.2 p e).2.1.hasFDerivAt)
      (ne.mono fun q e => (h t q.1 q.2 p e).2.2.1)
  have dm (t s x p) (hz : (t,((s,x),p)) ∈ S) :
      HasFDerivAt (fun q : (ℝ × E) × P => f t q.1.1 q.1.2 q.2)
        (M (t,((s,x),p))) ((s,x),p) := by
    let g := fun q : (ℝ × E) × P => (t,q)
    have cg : ContinuousAt g ((s,x),p) := by unfold g; fun_prop
    have ne := cg.eventually (ho.eventually_mem hz)
    exact combine (fun q : ℝ × E => f t q.1 q.2) (L ∘ g) (d ∘ g)
      ((cl _ hz).comp (f := g) cg)
      (((cd _ hz).continuousAt (ho.mem_nhds hz)).comp (f := g) cg)
      (ne.mono fun q e => dl t q.1.1 q.1.2 q.2 e)
      (ne.mono fun q e => (h t q.1.1 q.1.2 q.2 e).2.2.2)
  have dn (z) (hz : z ∈ S) :
      HasFDerivAt (fun q : Data E P => f q.1 q.2.1.1 q.2.1.2 q.2.2) (N z) z :=
    combine (fun t (q : (ℝ × E) × P) => f t q.1.1 q.1.2 q.2) A M
      ((ca' z hz).continuousAt (ho.mem_nhds hz)) (cm z hz)
      ((ho.eventually_mem hz).mono fun q e => (h _ _ _ _ e).1.hasFDerivAt)
      ((ho.eventually_mem hz).mono fun q e => dm _ _ _ _ e)
  constructor
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
    refine ⟨fun z hz => (dn z hz).differentiableAt.differentiableWithinAt, by simp,?_⟩
    exact contDiffOn_zero.mpr ((show ContinuousOn N S from fun z hz =>
      (cn z hz).continuousWithinAt).congr fun z hz => (dn z hz).fderiv)
  intro t s x p hz
  let g := fun q : E × P => (t,((s,q.1),q.2))
  have cg : ContinuousAt g (x,p) := by unfold g; fun_prop
  have ne := cg.eventually (ho.eventually_mem hz)
  exact combine (f t s) (c ∘ g) (d ∘ g)
    (((cc _ hz).continuousAt (ho.mem_nhds hz)).comp (f := g) cg)
    (((cd _ hz).continuousAt (ho.mem_nhds hz)).comp (f := g) cg)
    (ne.mono fun q e => (h t s q.1 q.2 e).2.2.1)
    (ne.mono fun q e => (h t s q.1 q.2 e).2.2.2)

theorem dependence : Specs.FourVolumes.EQ02.C03_03.dependence.{u,v} := by
  intro E _ _ _ P _ _ _ F D B hc hd bc bd
  have cf := fieldCont F
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd
  obtain ⟨ho,cv,_,_,sol⟩ := C02_07.openDomain F hl
  obtain ⟨cy,dy⟩ := stateVariation F D hc hd
  obtain ⟨cz,dz⟩ := paramVariation F D B hc hd bc bd
  let v := fun z : Data E P => solutionValue F z.1 z.2.1.1 z.2.1.2 z.2.2
  let y := fun z : Data E P => fderiv ℝ (timeMap F z.1 z.2.1.1 z.2.2) z.2.1.2
  let a := fun z : Data E P => F.eval z.1 (v z) z.2.2
  let b := fun z : Data E P => -(y z (F.eval z.2.1.1 z.2.1.2 z.2.2))
  have cv' : ContinuousOn v (solutionDomain F) := continuousOn_iff_continuous_domRestrict.mpr cv
  have ca : ContinuousOn a (solutionDomain F) := by
    apply cf.comp (f := fun z : Data E P => ((z.1,v z),z.2.2))
      ((continuousOn_fst.prodMk cv').prodMk continuousOn_snd.snd)
    rintro ⟨t,⟨s,x⟩,p⟩ h
    change ((t,solutionValue F t s x p),p) ∈ F.domain
    rw [(Canonical.parameter_eval F s x p t h).1]
    exact (sol s x p h.1).1.1.2.1 t h.2
  have cb : ContinuousOn b (solutionDomain F) :=
    (cy.clm_apply (cf.comp continuousOn_snd (fun _ h => h.1))).neg
  have terminal (t s : ℝ) (x : E) (p : P) (h : (t,((s,x),p)) ∈ solutionDomain F) :
      HasDerivAt (fun r => solutionValue F r s x p) (F.eval t (F.solutionCurve s x p t) p) t := by
    have d := (sol s x p h.1).1.1.2.2.2.2 t h.2
    apply (d.hasDerivAt ((F.maximalInterval s x p).isOpen.mem_nhds h.2)).congr_of_eventuallyEq
    filter_upwards [(F.maximalInterval s x p).isOpen.eventually_mem h.2] with r hr
    exact (Canonical.parameter_eval F s x p r ⟨h.1,hr⟩).1
  have jj := joint ho (solutionValue F) a b y (param F) ca cb cy cz (by
    intro t s x p h
    refine ⟨?_,startDerivative F D hc hd t s x p h,
      ((dy s x p h.1).2 t h.2).1,((dz s x p h.1).2 t h.2).1⟩
    change HasDerivAt _ (F.eval t (solutionValue F t s x p) p) t
    rw [(Canonical.parameter_eval F s x p t h).1]
    exact terminal t s x p h)
  refine ⟨jj.1,?_⟩
  intro s x p hs I g Y Z
  obtain ⟨⟨⟨hi,hg,cx,_⟩,_⟩,⟨si,_⟩,_⟩ := sol s x p hs
  obtain ⟨ys,hy⟩ := dy s x p hs
  obtain ⟨zs,hz⟩ := dz s x p hs
  refine ⟨zs,?_,?_⟩
  · intro t ht
    have h : (t,((s,x),p)) ∈ solutionDomain F := ⟨hs,ht⟩
    refine ⟨(hz t ht).1,(hz t ht).2,terminal t s x p h,startDerivative F D hc hd t s x p h,?_⟩
    have cg : ContinuousOn g I := (continuousOn_id.prodMk cx).prodMk continuousOn_const
    exact integralFormula hi.1 si ht (D ∘ g) Y (B ∘ g) Z
      (hc.comp cg hg) (bc.comp cg hg) ys zs
      (fun r hr => (hy r hr).2) (fun r hr => (hz r hr).2)
  · intro α L e d
    have total (t) (ht : t ∈ I) : HasFDerivAt (fun q => solutionValue F t s (α q) q)
        ((Y t).comp L + Z t) p := by
      have q := jj.2 t s x p ⟨hs,ht⟩
      rw [← e] at q
      subst x
      exact q.comp (f := fun r => (α r,r)) p (d.prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
    refine ⟨?_,total⟩
    have init := total s si
    have e1 : Y s = .id ℝ E := ys
    have e2 : Z s = 0 := zs
    simpa only [e1,e2,id_comp,add_zero] using init

end FourVolumes.EQ02.C03_03
