import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNoMax
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DEscape
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleField
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Covectors
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace JointTopology.Escape
open SmoothManifolds MorseData HandleBlock HandleData TangentBundleData
  VectorFieldData BundleOperationsData MaximalFlowData Filter Topology Set
noncomputable section
universe u
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {h : M → ℝ}
set_option maxHeartbeats 800000

theorem speed (D : Ascent S h) (x : M) (t : ℝ) (ht : t ∈ (D.F.interval x).carrier)
    (he : ∃ c g, IsChartExtension D.E h (D.F.curve x t) c g) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (d = 0 ↔ D.grad (D.F.curve x t) = 0) ∧
      HasDerivAt (fun s => h (D.F.curve x s)) d t := by
  let := D.R.space.topology
  let y := D.F.curve x t
  let r := D.g.form y (D.grad y) (D.grad y)
  have hz : D.grad y = 0 → r = 0 := by intro e; simp [r,e]
  have hp : D.grad y ≠ 0 → 0 < r := D.g.positive y _
  have hr : 0 ≤ r := by
    by_cases e : D.grad y = 0
    · exact (hz e).ge
    exact (hp e).le
  have hd : 0 < 1 + r := by linarith
  refine ⟨(1+r)⁻¹ * r, mul_nonneg (inv_nonneg.mpr hd.le) hr, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hd]; linarith
  · exact ⟨fun e => by
      by_contra hn
      exact (mul_pos (inv_pos.mpr hd) (hp hn)).ne' e,
      fun e => by rw [hz e, mul_zero]⟩
  · apply SmoothHandle.Field.along D.maximal ht _ he
    intro G hG
    obtain ⟨H,hH,hv⟩ := D.dh y
    have eq : G = H := Subtype.ext (hG.trans hH.symm)
    change (D.X.val y).val G = _
    rw [eq, ← hv, D.normalized, map_smul, smul_eq_mul]

theorem complete (D : Ascent S h) (hc : ∀ r, IsCompact (sublevel h r))
    (he : ∀ y, ∃ c g, IsChartExtension D.E h y c g) (x : M) :
    (D.F.interval x).carrier = univ := by
  let I := D.F.interval x
  let f := fun t => h (D.F.curve x t)
  have h0 : 0 ∈ I.carrier := (D.maximal x).1
  have der (t) (ht : t ∈ I.carrier) :
      DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t ∧ deriv f t ≤ 1 := by
    obtain ⟨d,h₁,h₂,_,hd⟩ := speed D x t ht (he _)
    exact ⟨hd.differentiableAt,hd.deriv.symm ▸ h₁,hd.deriv.symm ▸ h₂⟩
  have cv : Convex ℝ I.carrier := convex_iff_ordConnected.mpr I.ordConnected
  have df : DifferentiableOn ℝ f I.carrier := fun t ht => (der t ht).1.differentiableWithinAt
  have di := df.mono interior_subset
  have mono := monotoneOn_of_deriv_nonneg cv df.continuousOn di
    (fun t ht => (der t (interior_subset ht)).2.1)
  have upper (b : ℝ) (t) (ht : t ∈ I.carrier) (hb : t ≤ b) :
      f t ≤ f 0 + max b 0 := by
    rcases le_total t 0 with hneg|hpos
    · exact (mono ht h0 hneg).trans (le_add_of_nonneg_right (le_max_right _ _))
    have est := cv.image_sub_le_mul_sub_of_deriv_le df.continuousOn di
      (fun t ht => (der t (interior_subset ht)).2.2) 0 h0 t ht hpos
    linarith [le_max_left b 0]
  have right : ¬ BddAbove I.carrier := by
    intro hb
    let b := sSup I.carrier
    obtain ⟨ε,hε,esc⟩ := Flow.escape.2.1 D.E D.B D.X x I _ (D.maximal x) b
      (isLUB_csSup I.nonempty hb) _ (hc (f 0 + max b 0))
    obtain ⟨t,ht,lt⟩ := exists_lt_of_lt_csSup I.nonempty (sub_lt_self b hε)
    exact esc t ht lt (upper b t ht (le_csSup hb ht))
  have left : ¬ BddBelow I.carrier := by
    intro hb
    let b := sInf I.carrier
    obtain ⟨ε,hε,esc⟩ := Flow.escape.1 D.E D.B D.X x I _ (D.maximal x) b
      (isGLB_csInf I.nonempty hb) _ (hc (f 0 + max (b+1) 0))
    obtain ⟨t,ht,lt⟩ := exists_lt_of_csInf_lt I.nonempty (lt_add_of_pos_right b (lt_min hε zero_lt_one))
    exact esc t ht (lt.trans_le (add_le_add_right (min_le_left ε 1) b))
      (upper _ t ht (lt.le.trans (add_le_add_right (min_le_right ε 1) b)))
  apply eq_univ_of_forall
  intro t
  obtain ⟨l,hl,hlt⟩ := not_bddBelow_iff.mp left t
  obtain ⟨r,hr,hrt⟩ := not_bddAbove_iff.mp right t
  exact I.ordConnected.out hl hr ⟨hlt.le,hrt.le⟩


/-- A compact forward tail with isolated possible cluster points converges.
A connected late tail cannot cross an isolating neighborhood's frontier. -/
theorem isolatedLimit [T2Space M] [LocallyCompactSpace M]
    {γ : ℝ → M} (cg : Continuous γ) {K : Set M} (ck : IsCompact K)
    (tail : ∀ᶠ t in atTop, γ t ∈ K) {P : M → Prop}
    (cluster : ∀ p, MapClusterPt p atTop γ → P p)
    (iso : ∀ p, P p → ∀ᶠ q in 𝓝 p, P q → q = p) :
    ∃ p, P p ∧ Tendsto γ atTop (𝓝 p) := by
  obtain ⟨p,_,hp⟩ := ck.exists_mapClusterPt_of_frequently tail.frequently
  refine ⟨p,cluster p hp,?_⟩
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨V,⟨pv,ov⟩,sub⟩ := (hasBasis_opens_closure p).mem_iff.mp
    (inter_mem hU (iso p (cluster p hp)))
  have avoid : ∀ᶠ t in atTop, γ t ∉ closure V \ V := by
    by_contra hn
    have freq : ∃ᶠ t in atTop, γ t ∈ closure V \ V := not_eventually.mp hn |>.mono
      (fun _ h => not_not.mp h)
    obtain ⟨q,⟨_,hq,nq⟩,cq⟩ := (ck.inter_right (isClosed_closure.sdiff ov)
      ).exists_mapClusterPt_of_frequently (freq.and_eventually tail |>.mono
        (fun _ ht => ⟨ht.2,ht.1⟩))
    exact nq (((sub hq).2 (cluster q cq)).symm ▸ pv)
  obtain ⟨a,ha⟩ := eventually_atTop.1 avoid
  obtain ⟨t,ht,ht'⟩ := ((mapClusterPt_iff_frequently.mp hp V (ov.mem_nhds pv)
    ).and_eventually (eventually_ge_atTop a)).exists
  have inc : γ '' Ici a ⊆ V := by
    apply (isPreconnected_Ici.image γ cg.continuousOn).subset_of_closure_inter_subset ov
      ⟨γ t,mem_image_of_mem _ ht',ht⟩
    rintro _ ⟨hy,s,hs,rfl⟩
    exact by_contra fun hn => ha s hs ⟨hy,hn⟩
  exact eventually_atTop.2 ⟨a,fun s hs => (sub (subset_closure
    (inc (mem_image_of_mem _ hs)))).1⟩

def HeightLaw (D : Ascent S h) : Prop :=
  ∀ x t, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (d = 0 ↔ IsCritical S h (D.F.curve x t)) ∧
    HasDerivAt (fun s => h (D.F.curve x s)) d t

theorem converge (D : Ascent S h) (hm : IsMorse S h)
    (hc : ∀ r, IsCompact (sublevel h r))
    (full : ∀ x, (D.F.interval x).carrier = univ) (law : HeightLaw D)
    (x : M) (hx : x ∈ bounded h D.F) :
    ∃ p, IsCritical S h p ∧ Tendsto (D.F.curve x) atTop (𝓝 p) := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  have allT (y : M) (t : ℝ) : t ∈ (D.F.interval y).carrier := by rw [full]; trivial
  have cg : Continuous (D.F.curve x) := continuousOn_univ.mp (full x ▸
    (D.maximal x).2.2.1.1)
  obtain ⟨b,hb⟩ := hx
  refine isolatedLimit cg (hc b) ((eventually_ge_atTop 0).mono hb) ?_
    (fun p hp => LocalMorse.hessian.2.2.2.2 S h p (hm.2 p hp))
  let f := h ∘ D.F.curve x
  have mono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · intro t
      obtain ⟨_,_,_,_,hd⟩ := law x t
      exact hd.differentiableAt
    · intro t
      obtain ⟨_,hd,_,_,hd'⟩ := law x t
      exact hd'.deriv.symm ▸ hd
  have bdd : BddAbove (range f) := by
    refine ⟨b,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (mono (le_max_left t 0)).trans (hb _ (le_max_right _ _))
  have lim := tendsto_atTop_ciSup mono bdd
  intro p hp
  obtain ⟨u,hu,hu'⟩ := hp.exists_seq_tendsto
  have constant (s : ℝ) : h (D.F.curve p s) = ⨆ t, f t := by
    have cont : ContinuousAt (fun q => D.F.curve q s) p :=
      ((Flow.flow.2.1 D.E D.B D.X D.F D.maximal).2 (s,p) (allT p s)).1.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    have hl := ((HandleBlock.scalarCont hm.1).continuousAt.comp cont).tendsto.comp hu
    refine tendsto_nhds_unique hl ((lim.comp
      (tendsto_atTop_add_const_right _ s hu')).congr ?_)
    exact fun n =>
      ((Flow.flow.2.2.1 D.E D.B D.X D.F D.maximal x (u n)
        (allT x _)).2 s (allT x _ ) |>.symm |> congrArg h)
  obtain ⟨d,_,_,hd,hd'⟩ := law p 0
  have eq := hd'.unique ((hasDerivAt_const (0 : ℝ) (⨆ t, f t)).congr_of_eventuallyEq
    (Eventually.of_forall constant))
  simpa only [(D.maximal p).2.1] using hd.mp eq


open MeasureTheory
open scoped ContDiff

/-- A family of flow evaluations with fewer than m parameters is chart-null.
Only one smooth chart of initial states is needed at each parameter. -/
theorem flowImageNull (D : Ascent S h) (full : ∀ x, (D.F.interval x).carrier = univ)
    {k : ℕ} (hk : k < m) (U : Set (Euclidean k))
    (τ : Euclidean k → ℝ) (z : Euclidean k → M)
    (smooth : ∀ w ∈ U, ContDiffAt ℝ ∞ τ w ∧ ContinuousAt z w ∧
      ∃ c ∈ S.smoothStructure.val, z w ∈ c.source ∧
        ContDiffAt ℝ ∞ (fun v => (c (z v)).val) w) :
    SardData.IsNull S ((fun v => D.F.curve (z v) (τ v)) '' U) := by
  let y := fun v => D.F.curve (z v) (τ v)
  obtain ⟨g,hg,hl,_⟩ := D.same.2
  have back : IsSmooth D.E S id := (show g = id from funext hl) ▸ hg
  intro d hd
  suffices volume ((fun v => (d (y v)).val) '' (U ∩ y ⁻¹' d.source)) = 0 by
    apply measure_mono_null _ this
    rintro _ ⟨_,⟨⟨v,hv,rfl⟩,hy⟩,rfl⟩
    exact ⟨v,⟨hv,hy⟩,rfl⟩
  apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
  rintro w ⟨hw,hdw⟩
  obtain ⟨st,cz,c,hc,hcw,sc⟩ := smooth w hw
  obtain ⟨e,he,hew⟩ := D.E.smoothStructure.property.1.1 (z w)
  obtain ⟨e',he',hew'⟩ := D.E.smoothStructure.property.1.1 (y w)
  obtain ⟨A,oA,aA,G,sG,eqG⟩ := (D.same.1 (z w)).2 c hc e he hcw hew
  have se : ContDiffAt ℝ ∞ (fun v => (e (z v)).val) w :=
    ((sG.contDiffAt (oA.mem_nhds aA)).comp w sc).congr_of_eventuallyEq
      (eqG.comp_tendsto cz).symm
  have sf := (Flow.flow.2.1 D.E D.B D.X D.F D.maximal).2 (τ w,z w)
    (show τ w ∈ (D.F.interval (z w)).carrier by rw [full]; trivial)
  obtain ⟨B,oB,aB,H,sH,eqH⟩ := sf.2 e he e' he' hew hew'
  have ct : ContinuousAt (fun v => (τ v,z v)) w := st.continuousAt.prodMk cz
  have cy : ContinuousAt y w := sf.1.comp (f := fun v => (τ v,z v)) ct
  have se' : ContDiffAt ℝ ∞ (fun v => (e' (y v)).val) w :=
    ((sH.contDiffAt (oB.mem_nhds aB)).comp w (st.prodMk se)).congr_of_eventuallyEq
      (eqH.comp_tendsto ct).symm
  obtain ⟨C,oC,aC,J,sJ,eqJ⟩ := (back (y w)).2 e' he' d hd hew' hdw
  have sd : ContDiffAt ℝ ∞ (fun v => (d (y v)).val) w :=
    ((sJ.contDiffAt (oC.mem_nhds aC)).comp w se').congr_of_eventuallyEq
      (eqJ.comp_tendsto cy).symm
  obtain ⟨W,hW,oW,wW⟩ := mem_nhds_iff.mp
    ((sd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  refine ⟨W,oW,wW,measure_mono_null (image_mono inter_subset_right)
    (Ch04.euclidean_image_null_of_dimension_lt hk W _ oW ?_)⟩
  exact fun v hv => ((show ContDiffAt ℝ 1 (fun v => (d (y v)).val) v from hW hv).differentiableAt one_ne_zero).differentiableWithinAt

theorem orbitNull (D : Ascent S h) (full : ∀ x, (D.F.interval x).carrier = univ)
    (hm : 2 ≤ m) (x : M) : SardData.IsNull S (range (D.F.curve x)) := by
  have hn := flowImageNull D full (k := 1) hm univ (fun v => v 0) (fun _ => x)
    (by
      intro w _
      obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
      exact ⟨(contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffAt,
        continuousAt_const,c,hc,hx,contDiffAt_const⟩)
  intro d hd
  apply measure_mono_null (image_mono (inter_subset_inter (by rintro _ ⟨t,rfl⟩; exact ⟨fun _ => t,mem_univ _,rfl⟩) (Subset.refl _))) (hn d hd)


theorem planeNull (D : Ascent S h) (full : ∀ x, (D.F.interval x).carrier = univ)
    {p : M} (P : Patch S h p) (s : ℝ) :
    SardData.IsNull S {x | D.F.curve x s ∈ P.plane} := by
  let e := P.model.e
  let C : Euclidean P.k ≃L[ℝ] V P.k :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P.k => ℝ)).symm
  let i : Euclidean P.k → Space P.k P.l := fun v => (C v,0)
  have si : ContDiff ℝ ∞ i := C.contDiff.prodMk contDiff_const
  have hk : P.k < m := (Nat.lt_add_of_pos_right P.pos).trans_eq P.dim
  have hn := flowImageNull D full hk (i ⁻¹' e.target) (fun _ => -s) (e.symm ∘ i)
    (by
      intro w hw
      have hw' : i w ∈ e.target := hw
      obtain ⟨c,hc,sub,U,g,j,_,_,sj,_,eq⟩ := P.model.smooth
      refine ⟨contDiffAt_const,(e.symm.continuousAt hw').comp si.continuous.continuousAt,
        c,hc,sub (e.map_target hw'),?_⟩
      apply ((sj.contDiffAt (e.open_target.mem_nhds hw')).comp w si.contDiffAt).congr_of_eventuallyEq
      filter_upwards [si.continuous.continuousAt (e.open_target.mem_nhds hw')] with v hv
      exact (eq _ hv).symm)
  intro d hd
  apply measure_mono_null (image_mono (inter_subset_inter _ (Subset.refl _))) (hn d hd)
  intro x hx
  let y := D.F.curve x s
  have hy : y ∈ e.source := P.sub hx.1
  let w := C.symm (e y).1
  have iw : i w = e y := Prod.ext (C.apply_symm_apply _) hx.2.symm
  refine ⟨w,show i w ∈ e.target by rw [iw]; exact e.map_source hy,?_⟩
  have law := (Flow.flow.2.2.1 D.E D.B D.X D.F D.maximal x s
    (by rw [full]; trivial)).2 (-s) (by rw [full]; trivial)
  simp only [Function.comp_apply,iw,e.left_inv hy]
  simpa only [add_neg_cancel,(D.maximal x).2.1] using law

theorem boundedNull (D : Ascent S h) (full : ∀ x, (D.F.interval x).carrier = univ)
    (hits : ∀ x ∈ bounded h D.F, ∃ p n, D.F.curve x (n : ℕ) ∈ (D.patch p).plane) :
    SardData.IsNull S (bounded h D.F) := by
  let := S.topologicalManifold.secondCountable
  let : Countable {x // IsCritical S h x} :=
    Pairwise.countable_of_isOpen_disjoint (s := fun p => (D.patch p).U)
      D.disjoint (fun p => (D.patch p).openU) (fun p => ⟨_,(D.patch p).center⟩)
  intro d hd
  let A := fun p (n : ℕ) => (fun y => (d y).val) ''
    ({x | D.F.curve x n ∈ (D.patch p).plane} ∩ d.source)
  have hn : volume (⋃ p, ⋃ n, A p n) = 0 := measure_iUnion_null fun p =>
    measure_iUnion_null fun n => planeNull D full (D.patch p) n d hd
  apply measure_mono_null _ hn
  rintro _ ⟨x,⟨hx,hs⟩,rfl⟩
  obtain ⟨p,n,hp⟩ := hits x hx
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨n,x,⟨hp,hs⟩,rfl⟩⟩


lemma transfer {b : ModelKind} {T : Manifold m b M} (sm : IsSmooth T S id)
    {x : M} {c} {g} (ext : IsChartExtension S h x c g) :
    ∃ d f, IsChartExtension T h x d f ∧
      (fderiv ℝ g (c x).val = 0 → fderiv ℝ f (d x).val = 0) := by
  obtain ⟨hc,hx,U,oU,hU,sg,eg⟩ := ext
  obtain ⟨d,hd,dx⟩ := T.smoothStructure.property.1.1 x
  obtain ⟨V,oV,hV,F,sF,eF⟩ := (sm x).2 d hd c hc dx hx
  have eq : F (d x).val = (c x).val := eF.eq_of_nhds
  have mem : F (d x).val ∈ U := eq.symm ▸ hU
  refine ⟨d,g ∘ F,⟨hd,dx,V ∩ F ⁻¹' U,sF.continuousOn.isOpen_inter_preimage oV oU,
    ⟨hV,mem⟩,sg.comp (sF.mono inter_subset_left) (fun _ ha => ha.2),?_⟩,?_⟩
  · filter_upwards [eF,eg] with y hy he using (congrArg g hy).trans he
  · intro hz
    rw [fderiv_comp _ ((sg.contDiffAt (oU.mem_nhds mem)).differentiableAt (by simp))
      ((sF.contDiffAt (oV.mem_nhds hV)).differentiableAt (by simp)),eq,hz]
    rfl

lemma Ascent.back (D : Ascent S h) : IsSmooth D.E S id := by
  obtain ⟨g,hg,hl,_⟩ := D.same.2
  exact (show g = id from funext hl) ▸ hg

lemma extensions (D : Ascent S h) (hm : IsMorse S h) (x : M) :
    ∃ c g, IsChartExtension D.E h x c g := by
  obtain ⟨_,_,e⟩ := HandleBlock.extension hm.1 x
  obtain ⟨c,g,hc,_⟩ := transfer D.back e
  exact ⟨c,g,hc⟩

lemma zero_iff (D : Ascent S h) (hm : IsMorse S h) (x : M) :
    D.grad x = 0 ↔ IsCritical S h x := by
  let := D.R.space.topology
  obtain ⟨H,eq,hv⟩ := D.dh x
  constructor
  · intro hz
    obtain ⟨c,g,ext⟩ := extensions D hm x
    have hg : fderiv ℝ g (c x).val = 0 := by
      ext v
      rw [← lift_eval D.B (fun _ => v) ext H eq, ← hv, hz]
      simp
    obtain ⟨d,f,hd,hf⟩ := transfer D.same.1 ext
    exact ⟨d,f,hd,hf hg⟩
  · rintro ⟨c,g,ext,hg⟩
    obtain ⟨d,f,hd,hf⟩ := transfer D.back ext
    by_contra hn
    have pos := D.g.positive x _ hn
    let v := D.B.fiberCoordinates.equiv d hd.1 x hd.2.1 (D.grad x)
    have he : liftVector D.B d (fun _ => v) x = D.grad x := by
      simp [liftVector,v,hd.1,hd.2.1]
    have ev := lift_eval D.B (fun _ => v) hd H eq
    rw [he,← hv,hf hg] at ev
    exact pos.ne' ev


theorem heightLaw (D : Ascent S h) (hm : IsMorse S h)
    (full : ∀ x, (D.F.interval x).carrier = univ) : HeightLaw D := by
  intro x t
  obtain ⟨d,lo,hi,eq,dh⟩ := speed D x t (by rw [full]; trivial) (extensions D hm _)
  exact ⟨d,lo,hi,eq.trans (zero_iff D hm _),dh⟩

lemma germExtension {x : M} (G : SmoothGerm S x) {r : M → ℝ}
    (hg : G.val = Germ.ofFun r) (c) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    ∃ f, IsChartExtension S r x c f := by
  obtain ⟨u,hu,he⟩ := (mem_smoothGermAlgebra_iff S x _).mp G.property
  obtain ⟨U,ho,hy,F,hF,h⟩ := hu.2 c hc hx
  refine ⟨fun y => F y 0,hc,hx,U,ho,hy,?_,?_⟩
  · exact (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp_contDiffOn hF
  · filter_upwards [h,Germ.coe_eq.mp (he.symm.trans hg)] with y hy' hy''
    exact (congrFun hy' 0).trans hy''

lemma testVelocity (D : Ascent S h) {x : M} (γ : ℝ → M)
    (h0 : γ 0 = x) (hc : ContinuousAt γ 0)
    (c) (hs : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (hd : DifferentiableAt ℝ (fun t => (c (γ t)).val) 0) :
    ∃ v : TangentSpace D.E x, ∀ (r : M → ℝ) (G : SmoothGerm D.E x),
      G.val = Germ.ofFun r → HasDerivAt (fun t => r (γ t)) (v.val G) 0 := by
  subst x
  obtain ⟨e,he,hy⟩ := D.E.smoothStructure.property.1.1 (γ 0)
  obtain ⟨U,ho,hu,F,sF,eq⟩ := (D.same.1 (γ 0)).2 c hs e he hx hy
  have de : DifferentiableAt ℝ (fun t => (e (γ t)).val) 0 :=
    (((sF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).comp 0 hd
      ).congr_of_eventuallyEq (eq.comp_tendsto hc).symm
  refine ⟨liftVector D.B e (fun _ => deriv (fun t => (e (γ t)).val) 0) (γ 0),?_⟩
  intro r G hg
  obtain ⟨g,ext⟩ := germExtension G hg e he hy
  rw [lift_eval D.B _ ext G hg]
  obtain ⟨_,_,V,oV,hV,sg,eg⟩ := ext
  exact ((((sg.contDiffAt (oV.mem_nhds hV)).differentiableAt (by simp)
    ).hasFDerivAt.comp_hasDerivAt 0 de.hasDerivAt)).congr_of_eventuallyEq
      (eg.comp_tendsto hc).symm

lemma positiveAxis (D : Ascent S h) (p : {x // IsCritical S h x}) (x : M)
    (hx : x ∈ (D.patch p).U) (i : Fin (D.patch p).l) :
    ∃ C : SmoothGerm D.E x, C.val = Germ.ofFun (fun y => ((D.patch p).model.e y).2 i) ∧
      (D.grad x).val C = 2 * ((D.patch p).model.e x).2 i := by
  let := D.R.space.topology
  let P := D.patch p
  let e := P.model.e
  have hxe : x ∈ e.source := P.sub hx
  let b : V P.l := EuclideanSpace.single i 1
  let w := fun t : ℝ => ((e x).1, (e x).2 + t • b)
  have w0 : w 0 = e x := by simp [w]
  have wt : w 0 ∈ e.target := w0.symm ▸ e.map_source hxe
  have db : HasDerivAt (fun t : ℝ => (e x).2 + t • b) b 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add (e x).2)
  have dw : DifferentiableAt ℝ w 0 :=
    ((hasDerivAt_const (0 : ℝ) (e x).1).prodMk db).differentiableAt
  let γ := e.symm ∘ w
  have cg : ContinuousAt γ 0 := (e.symm.continuousAt wt).comp dw.continuousAt
  have g0 : γ 0 = x := by simp [γ,w0,e.left_inv hxe]
  obtain ⟨c,hc,sub,_,_,j,_,_,sj,_,eq⟩ := P.model.smooth
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ e.target :=
    dw.continuousAt (e.open_target.mem_nhds wt)
  have dg : DifferentiableAt ℝ (fun t => (c (γ t)).val) 0 := by
    apply (((sj.contDiffAt (e.open_target.mem_nhds wt)).differentiableAt
      (by simp)).comp 0 dw).congr_of_eventuallyEq
    filter_upwards [ev] with t ht using (eq _ ht).symm
  obtain ⟨v,hv⟩ := testVelocity D γ g0 cg c hc (sub hxe) dg
  obtain ⟨A,C,hA,hC,flat⟩ := D.flat p x hx
  refine ⟨C i,hC i,?_⟩
  have va (l) : v.val (A l) = 0 := by
    apply (hv _ _ (hA l)).unique
    apply (hasDerivAt_const (0 : ℝ) ((e x).1 l)).congr_of_eventuallyEq
    filter_upwards [ev] with t ht
    change (e (e.symm (w t))).1 l = _
    rw [e.right_inv ht]
  have vc (l) : v.val (C l) = b l := by
    apply (hv _ _ (hC l)).unique
    apply (((EuclideanSpace.proj l : V P.l →L[ℝ] ℝ).hasFDerivAt
      ).comp_hasDerivAt 0 db).congr_of_eventuallyEq
    filter_upwards [ev] with t ht
    change (e (e.symm (w t))).2 l = _
    rw [e.right_inv ht]; rfl
  obtain ⟨H,hH,dh⟩ := D.dh x
  have vh : v.val H = 2 * (e x).2 i := by
    apply (hv _ _ hH).unique
    have aux := db.norm_sq.const_add (h p.val - ‖(e x).1‖^2)
    simp only [zero_smul,add_zero,b,EuclideanSpace.inner_single_right,
      conj_trivial,one_mul] at aux
    apply aux.congr_of_eventuallyEq
    filter_upwards [ev] with t ht
    change h (e.symm (w t)) = _
    rw [P.model.form _ (e.map_target ht)]
    change h p.val - ‖(e (e.symm (w t))).1‖^2 + ‖(e (e.symm (w t))).2‖^2 = _
    rw [e.right_inv ht]
  rw [← dh,flat] at vh
  simpa [va,vc,b,EuclideanSpace.single,PiLp.single_apply] using vh


lemma vanishingTail {u : ℝ → ℝ} {a : ℝ} (lim : Tendsto u atTop (𝓝 0))
    (der : ∀ t, a ≤ t → ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt u (c * u t) t) : u a = 0 := by
  let v := fun t => u t ^ 2
  have dv (t) (ht : t ∈ Ici a) : DifferentiableAt ℝ v t ∧ 0 ≤ deriv v t := by
    obtain ⟨c,hc,hd⟩ := der t ht
    refine ⟨(hd.fun_pow 2).differentiableAt,?_⟩
    unfold v
    rw [(hd.fun_pow 2).deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one]
    nlinarith [mul_nonneg hc (sq_nonneg (u t))]
  have diff : DifferentiableOn ℝ v (Ici a) := fun t ht => (dv t ht).1.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ici a) diff.continuousOn
    (diff.mono interior_subset) (fun t ht => (dv t (interior_subset ht)).2)
  have hle : v a ≤ (0 : ℝ)^2 := ge_of_tendsto (lim.pow 2)
    ((eventually_ge_atTop a).mono (fun _ ht => mono (mem_Ici.mpr le_rfl) ht ht))
  unfold v at hle
  nlinarith

theorem hitsPlane (D : Ascent S h) (full : ∀ x, (D.F.interval x).carrier = univ)
    (x : M) (p : {x // IsCritical S h x})
    (lim : Tendsto (D.F.curve x) atTop (𝓝 p.val)) :
    ∃ n : ℕ, D.F.curve x n ∈ (D.patch p).plane := by
  let := D.R.space.topology
  let P := D.patch p
  let e := P.model.e
  obtain ⟨a,ha⟩ := eventually_atTop.mp (lim.eventually (P.openU.eventually_mem P.center))
  obtain ⟨n,hn⟩ := exists_nat_gt a
  refine ⟨n,ha _ hn.le,?_⟩
  ext i
  let r := fun y => (e y).2 i
  have cr : ContinuousAt r p.val := (EuclideanSpace.proj i : V P.l →L[ℝ] ℝ).continuous.continuousAt.comp
    (e.continuousAt P.model.center).snd
  have z : r p.val = 0 := by simp [r,e,P.model.zero]
  have hlim : Tendsto (fun t => r (D.F.curve x t)) atTop (𝓝 0) :=
    z ▸ cr.tendsto.comp lim
  apply vanishingTail (a := (n : ℝ)) hlim
  intro t ht
  let y := D.F.curve x t
  obtain ⟨C,hC,grad⟩ := positiveAxis D p y (ha t (hn.le.trans ht)) i
  let q := D.g.form y (D.grad y) (D.grad y)
  have hq : 0 ≤ q := by
    by_cases hz : D.grad y = 0
    · simp [q,hz]
    exact (D.g.positive _ _ hz).le
  refine ⟨(1+q)⁻¹ * 2,by positivity,?_⟩
  obtain ⟨c,hc,hy⟩ := D.E.smoothStructure.property.1.1 y
  apply SmoothHandle.Field.along D.maximal (by rw [full]; trivial) _
    ⟨c,germExtension C hC c hc hy⟩
  intro G hG
  have eq : G = C := Subtype.ext (hG.trans hC.symm)
  change (D.X.val y).val G = _
  rw [eq,D.normalized]
  change (1+q)⁻¹ * (D.grad y).val C = _
  rw [grad,mul_assoc]

theorem conclusions (D : Ascent S h) (hm : IsMorse S h)
    (hc : ∀ r, IsCompact (sublevel h r)) (hdim : 2 ≤ m) : Conclusions D := by
  have full := complete D hc (extensions D hm)
  have law := heightLaw D hm full
  have cv (x) (hx : x ∈ bounded h D.F) := converge D hm hc full law x hx
  refine ⟨full,law,?_,boundedNull D full ?_,orbitNull D full hdim⟩
  · intro x hx
    obtain ⟨p,hp,lim⟩ := cv x hx
    exact ⟨⟨p,hp⟩,lim,hitsPlane D full x ⟨p,hp⟩ lim⟩
  · intro x hx
    obtain ⟨p,hp,lim⟩ := cv x hx
    exact ⟨⟨p,hp⟩,hitsPlane D full x ⟨p,hp⟩ lim⟩


open CovectorData VectorFields

lemma makeField {E : Manifold m .euclidean M} (C : CotangentBundle E)
    (g : BundleDefs.RiemannianMetric C.realization) (hs : IsSmoothReal E h) :
    letI := C.realization.space.topology
    ∃ (grad : ∀ x, TangentSpace E x) (X : SmoothField C.tangent),
      (∀ x (v : TangentSpace E x), g.form x (grad x) v = v.val (functionGerm E h hs x)) ∧
      ∀ x, X.val x = (1 + g.form x (grad x) (grad x))⁻¹ • grad x := by
  let := C.realization.space.topology
  let := C.tangent.topology
  let := C.dual.space.topology
  obtain ⟨e,he,_,hinv⟩ := MetricSplittings.metric_duality.{u,u,u}.2 E C g
  let grad := fun x => (e x).symm (dFunction E h hs x)
  have dh (x) (v : TangentSpace E x) :
      g.form x (grad x) v = v.val (functionGerm E h hs x) := by
    rw [← he,show e x (grad x) = _ from (e x).apply_symm_apply (dFunction E h hs x)]
    rfl
  let Y : SmoothField C.tangent := ⟨grad,manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    C.dual.space.bundle.totalManifold.smoothStructure.property.1.1
    (fun p => (⟨p,dFunction E h hs p⟩ : Bundle.TotalSpace (Euclidean m) (CotangentFiber E)))
    _ (Covectors.differential_smooth E C h hs) hinv⟩
  let u : GlobalSmooth E := ⟨h,(mem_globalSmoothAlgebra_iff E _).mpr hs⟩
  let r := fun x => g.form x (grad x) (grad x)
  have sr : IsSmoothReal E r := by
    have eq : r = fun p => (Y.val p).val (globalToGerm E p u) := funext fun p => dh p _
    rw [eq]
    exact field_action_smooth E C.tangent Y u
  have nz (p) : 1 + r p ≠ 0 := by
    have nn : 0 ≤ r p := by
      by_cases hz : grad p = 0
      · simp [r,hz]
      exact (g.positive _ _ hz).le
    linarith
  exact ⟨grad,⟨fun x => (1+r x)⁻¹ • grad x,
    (TangentBundle.operations_smooth E C.tangent E id grad grad (fun x => (1+r x)⁻¹)).2
      Y.smooth (scalarContDiff_inv (scalarContDiff_add (scalarContDiff_const _ _ 1) sr) nz)⟩,
    dh,fun _ => rfl⟩


def joinCoords (k l : ℕ) : Space k l ≃L[ℝ] Euclidean (k+l) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => Fin.append (fun i => w.1 i) (fun i => w.2 i)
      invFun := fun z => (WithLp.toLp 2 (fun i => z (Fin.castAdd l i)),
        WithLp.toLp 2 (fun i => z (Fin.natAdd k i)))
      left_inv := by intro w; ext i <;> simp
      right_inv := fun _ => Fin.append_castAdd_natAdd
      map_add' := by
        intro x y
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
      map_smul' := by
        intro r x
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;> simp }

variable {E : Manifold m .euclidean M}

lemma morseChart (se : IsSmooth S E id) (es : IsSmooth E S id)
    {p : M} {k l : ℕ} (dim : k+l = m) (L : LocalModel S h p k l)
    (iso : ∀ᶠ q in 𝓝 p, IsCritical S h q → q = p) :
    ∃ i : TangentIndex E, p ∈ i.val.source ∧
      (∀ q ∈ i.val.source, IsCritical S h q → q = p) ∧
      (∀ x ∈ i.val.source, x ∈ L.e.source) ∧
      ∃ (a : Fin k → Fin m) (b : Fin l → Fin m),
        (∀ f : Fin m → ℝ, ∑ j, f j = (∑ j, f (a j)) + ∑ j, f (b j)) ∧
        (∀ x j, (i.val x).val (a j) = (L.e x).1 j) ∧
        ∀ x j, (i.val x).val (b j) = (L.e x).2 j := by
  subst m
  let J := joinCoords k l
  let H := J.toHomeomorph.trans (Homeomorph.Set.univ _).symm
  let V := {q | IsCritical S h q → q = p}
  let i : ModelData.ModelChart (k+l) .euclidean M :=
    (L.e.trans H.toOpenPartialHomeomorph).restr V
  have sub (x) (hx : x ∈ i.source) : x ∈ L.e.source := hx.1.1
  have hi : i ∈ E.smoothStructure.val := by
    have hA := E.smoothStructure.property
    have eq := hA.2 _ (maximalExtension_isContDiffAtlas hA.1) (subset_maximalExtension hA.1)
    refine (show i ∈ AtlasData.maximalExtension (⊤ : ℕ∞) E.smoothStructure.val from ?_) |> fun hh => (congrArg (fun A => i ∈ A) eq).mp hh
    intro d hd
    obtain ⟨c,hc,sc,U,g,j,oU,sg,sj,hg,hj⟩ := L.smooth
    have fwd (x) (hx : x ∈ i.source) :
        LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (c y).val) (fun y => (i y).val) x := by
      refine ⟨U,oU,(hg _ (sub _ hx)).1,J ∘ g,J.contDiff.comp_contDiffOn sg,?_⟩
      filter_upwards [L.e.open_source.mem_nhds (sub x hx)] with y hy
      exact congrArg J (hg y hy).2
    have rev (x) (hx : x ∈ i.source) :
        LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (i y).val) (fun y => (c y).val) x := by
      refine ⟨J.symm ⁻¹' L.e.target,L.e.open_target.preimage J.symm.continuous,?_,
        j ∘ J.symm,sj.comp J.symm.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
      · change J.symm (J (L.e x)) ∈ L.e.target
        rw [J.symm_apply_apply]
        exact L.e.map_source (sub x hx)
      · filter_upwards [L.e.open_source.mem_nhds (sub x hx)] with y hy
        change j (J.symm (J (L.e y))) = _
        rw [J.symm_apply_apply,hj _ (L.e.map_source hy),L.e.left_inv hy]
    apply contDiffCompatible_of_germs
    · intro x hx dx
      exact LocalCoordinateExtension.comp ((se x).2 c hc d hd (sc (sub _ hx)) dx) (rev x hx)
    · intro x dx hx
      exact LocalCoordinateExtension.comp (fwd x hx) ((es x).2 d hd c hc dx (sc (sub _ hx)))
  refine ⟨⟨i,hi⟩,⟨⟨L.center,mem_univ _⟩,mem_interior_iff_mem_nhds.mpr iso⟩,
    fun _ hx => interior_subset hx.2,sub,Fin.castAdd l,Fin.natAdd k,Fin.sum_univ_add,?_,?_⟩
  · exact fun x j => Fin.append_left (fun r => (L.e x).1 r) (fun r => (L.e x).2 r) j
  · exact fun x j => Fin.append_right (fun r => (L.e x).1 r) (fun r => (L.e x).2 r) j


abbrev Crit (S : Manifold m a M) (h : M → ℝ) := {x // IsCritical S h x}

structure Mark (S : Manifold m a M) (h : M → ℝ) (E : Manifold m .euclidean M)
    (p : Crit S h) where
  k : ℕ
  l : ℕ
  dim : k+l = m
  pos : 0 < l
  L : LocalModel S h p.val k l
  i : TangentIndex E
  center : p.val ∈ i.val.source
  only : ∀ q ∈ i.val.source, IsCritical S h q → q = p.val
  sub : i.val.source ⊆ L.e.source
  first : Fin k → Fin m
  second : Fin l → Fin m
  split : ∀ f : Fin m → ℝ, ∑ j, f j = (∑ j, f (first j)) + ∑ j, f (second j)
  left : ∀ x j, (i.val x).val (first j) = (L.e x).1 j
  right : ∀ x j, (i.val x).val (second j) = (L.e x).2 j

lemma markExists (se : IsSmooth S E id) (es : IsSmooth E S id) (bd : IsBoundaryless S)
    (hm : IsMorse S h) (nomax : ∀ p, ¬ IsLocalMax h p) (p : Crit S h) :
    Nonempty (Mark S h E p) := by
  have nd := hm.2 p.val p.property
  have hp : p.val ∉ boundary S := by rw [bd]; simp
  obtain ⟨c,g,H,he,_⟩ := hm.2 p.val p.property
  have idx : HasIndex S h p.val (negativeIndex H) := ⟨c,g,H,he,rfl⟩
  obtain ⟨l,dim,⟨L⟩⟩ := HandleBlock.model nd idx hp
  have pos : 0 < l := by
    by_contra! hn
    have hl : l = 0 := Nat.eq_zero_of_le_zero hn
    subst l
    apply nomax p.val
    filter_upwards [L.e.open_source.mem_nhds L.center] with y hy
    have z : (L.e y).2 = 0 := Subsingleton.elim _ _
    rw [L.form y hy,z,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact sub_le_self _ (sq_nonneg _)
  obtain ⟨i,hi,hi',sub,f,b,split,hf,hb⟩ := morseChart se es dim L
    (LocalMorse.hessian.2.2.2.2 S h p.val nd)
  exact ⟨⟨_,_,dim,pos,L,i,hi,hi',fun {_} => sub _,f,b,split,hf,hb⟩⟩

lemma regularNeighborhood (hm : IsMorse S h) (x) (hx : ¬ IsCritical S h x) :
    ∀ᶠ y in 𝓝 x, ¬ IsCritical S h y := by
  obtain ⟨c,g,v,W,oW,hW,hw⟩ := regularPatch hm.1 x hx
  filter_upwards [oW.mem_nhds hW] with y hy
  rintro ⟨d,f,hd⟩
  obtain ⟨hg,hn⟩ := hw y hy
  rw [(LocalMorse.hessian.2.1 S h y c d g f hd hg).1.2] at hn
  exact hn rfl


open BundleMetrics
lemma flatMetric (hm : IsMorse S h) (R : ∀ p : Crit S h, Mark S h E p)
    (C : CotangentBundle E) :
    letI := C.realization.space.topology
    ∃ (g : BundleDefs.RiemannianMetric C.realization) (U : Crit S h → Set M),
      LocallyFinite U ∧ Pairwise (fun p q => Disjoint (U p) (U q)) ∧
      ∀ p, IsOpen (U p) ∧ p.val ∈ U p ∧ U p ⊆ (R p).i.val.source ∧
        ∀ x ∈ U p, ∀ v w, g.form x v w =
          localForm C.realization.space.bundle (R p).i x v w := by
  classical
  let := C.realization.space.topology
  let B := C.realization.space.bundle
  let J := fun p => (R p).i
  have inj : Function.Injective J := by
    intro p q eq
    apply Subtype.ext
    exact (R q).only p.val (show p.val ∈ (J q).val.source by rw [← eq]; exact (R p).center)
      p.property
  let W := fun i : TangentIndex E => i.val.source ∩
    interior {x | ∀ p : Crit S h, p.val = x → i = J p}
  have cover (x) : ∃ i, x ∈ W i := by
    by_cases hx : IsCritical S h x
    · let p : Crit S h := ⟨x,hx⟩
      refine ⟨J p,(R p).center,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [(J p).val.open_source.mem_nhds (R p).center] with y hy
      intro q eq
      subst y
      exact congrArg J (Subtype.ext ((R p).only _ hy q.property).symm)
    obtain ⟨c,hc,hy⟩ := E.smoothStructure.property.1.1 x
    refine ⟨⟨c,hc⟩,hy,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [regularNeighborhood hm x hx] with y hny
    intro p eq
    subst y
    exact (hny p.property).elim
  obtain ⟨ρ,hr,sub⟩ := exists_smooth_partition E W
    (fun i => i.val.open_source.inter isOpen_interior) cover
  have subB : PartitionData.IsSubordinate B.baseSet ρ := by
    intro i
    rw [show B.baseSet i = i.val.source from C.realization.baseSet i]
    exact fun _ hx => (sub i hx).1
  let g := metricOfPartition B ρ hr subB
  let A := fun i => ModelData.sectionSupport (ρ i)
  let U := fun p => interior {x | ∀ i, x ∈ A i → i = J p}
  have lf : LocallyFinite A := hr.2.2.1
  have only (p) (x) (hx : x ∈ U p) : ∀ i, x ∈ A i → i = J p := interior_subset hx
  have single (p) (x) (hx : x ∈ U p) : ρ (J p) x = 1 := by
    have ht := hr.2.2.2 x
    rwa [finsum_eq_single _ (J p) (by
      intro i hi
      by_contra hn
      exact hi (only p x hx i (subset_closure hn)))] at ht
  have inc (p) : U p ⊆ A (J p) := by
    intro x hx
    exact subset_closure (show ρ (J p) x ≠ 0 by rw [single p x hx]; simp)
  refine ⟨g,U,(lf.comp_injective inj).subset inc,?_,?_⟩
  · intro p q hpq
    exact disjoint_left.mpr fun x hx hy => hpq (inj (only q x hy _ (inc p hx)))
  intro p
  refine ⟨isOpen_interior,mem_interior_iff_mem_nhds.mpr ?_,
    fun x hx => (sub _ (inc p hx)).1,?_⟩
  · filter_upwards [lf.eventually_subset (fun _ => isClosed_closure) p.val] with y hy
    intro i hi
    exact (show ∀ q : Crit S h, q.val = p.val → i = J q from
      interior_subset (sub i (hy hi)).2) p rfl
  · intro x hx v w
    change averagedForm B ρ _ x v w = _
    rw [averagedForm_eq_finsum,finsum_eq_single _ (J p),single p x hx,one_mul]
    intro i hi
    have hz : ρ i x = 0 := by
      by_contra hn
      exact hi (only p x hx i (subset_closure hn))
    rw [hz,zero_mul]


lemma ascend (bd : IsBoundaryless S) (hm : IsMorse S h) (nomax : ∀ p, ¬ IsLocalMax h p) :
    Nonempty (Ascent S h) := by
  obtain ⟨E,se,es⟩ := exists_boundaryless_euclidean_smoothManifold S bd
  have sm : IsSmoothReal E h := by
    intro x
    apply (scalarContDiffAt_iff _ _ _ _).mpr
    exact FrameData.VectorSmoothAt.comp (g := id) (f := h) S.smoothStructure.property.1.1
      ((scalarContDiffAt_iff _ _ _ _).mp (hm.1 x)) (es x)
  let R := fun p => Classical.choice (markExists se es bd hm nomax p)
  obtain ⟨C⟩ := BundleOperations.exists_cotangent E
  let := C.realization.space.topology
  obtain ⟨g,U,lf,dis,hU⟩ := flatMetric hm R C
  obtain ⟨grad,X,dh,hX⟩ := makeField C g sm
  obtain ⟨F,maximal⟩ := Flow.flow.1 E C.tangent X
  let patches : ∀ p : Crit S h, Patch S h p.val := fun p =>
    ⟨(R p).k,(R p).l,(R p).dim,(R p).pos,(R p).L,U p,(hU p).1,(hU p).2.1,
      (hU p).2.2.1.trans (R p).sub⟩
  refine ⟨⟨E,⟨se,id,es,fun _ => rfl,fun _ => rfl⟩,C.tangent,C.realization,g,grad,
    fun x => ⟨functionGerm E h sm x,rfl,dh x⟩,X,hX,patches,lf,dis,?_,F,maximal⟩⟩
  intro p P x hx
  let i := (R p).i
  have hi : x ∈ i.val.source := (hU p).2.2.1 hx
  have hb : x ∈ C.realization.space.bundle.baseSet i := by rw [C.realization.baseSet]; exact hi
  obtain ⟨z,hz,hv⟩ := C.tangent.fiberCoordinates.isCoordinates i.val i.property x hi
  refine ⟨z ∘ (R p).first,z ∘ (R p).second,?_,?_,?_⟩
  · intro j
    exact (hz _).trans (Germ.coe_eq.mpr (Eventually.of_forall fun y => (R p).left y j))
  · intro j
    exact (hz _).trans (Germ.coe_eq.mpr (Eventually.of_forall fun y => (R p).right y j))
  · intro v w
    rw [(hU p).2.2.2 x hx,localForm_apply,(R p).split]
    simp only [coordinateMap_of_mem _ i x hb,C.realization.coordinates i x hi,hv,
      Function.comp_apply,i,P,patches]

theorem escapeFlow_conditional : Contracts.noMaxExhaustionType.{u} → escapeType.{u} := by
  intro exhaustion m a M _ _ S bd dim nc
  obtain ⟨h,hm,lb,pr,hc,nomax⟩ := exhaustion S bd dim nc
  obtain ⟨D⟩ := ascend bd hm nomax
  exact ⟨h,hm,lb,pr,hc,nomax,D,conclusions D hm hc dim⟩

end
end JointTopology.Escape

section
universe manual_level0
theorem _root_.«JointTopology».«Escape».«escapeFlow» : _root_.«JointTopology».«Escape».«escapeType».{manual_level0} :=
  @_root_.«JointTopology».«Escape».«escapeFlow_conditional».{manual_level0} (@_root_.«JointTopology».«Contracts».«noMaxExhaustion».{manual_level0})
end
