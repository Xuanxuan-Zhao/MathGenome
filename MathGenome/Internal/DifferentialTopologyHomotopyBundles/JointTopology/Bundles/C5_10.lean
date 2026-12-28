import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BParallel
import Mathlib.Topology.Homotopy.Lifting
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.FlatTransport
open SmoothManifolds FormData Specs.Geo0702.Core.Principal Set Filter
open scoped Topology unitInterval
universe u
set_option maxHeartbeats 800000
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} {B : SmoothPrincipalBundle S L H P} (ω : Connection B)

private structure Sheet (_ω : Connection B) where
  val : P

private def π (p : Sheet ω) := B.proj p.val

variable {U V : Set M} {hu : IsOpen U} {hv : IsOpen V}
private def slice (s : LocalSection B U hu) (g : G) (x : U) : Sheet ω :=
  ⟨B.action.act (s.toFun x) g⟩

private theorem over (s : LocalSection B U hu) (g : G) (x : U) :
    π ω (slice ω s g x) = x.val := (B.proj_act _ _).trans (s.projects x)

private instance sheetTopology : TopologicalSpace (Sheet ω) where
  IsOpen W := ∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
    localForm B ω s = 0 → ∀ g, IsOpen (slice ω s g ⁻¹' W)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter := @fun _ _ h k _ _ s hs g => (h s hs g).inter (k s hs g)
  isOpen_sUnion := by
    intro A h U hu s hs g
    rw [preimage_sUnion]
    exact isOpen_biUnion fun W hw => h W hw s hs g

private theorem cont (s : LocalSection B U hu) (hs : localForm B ω s = 0) (g : G) :
    Continuous (slice ω s g) :=
  continuous_def.mpr fun _ h => h s hs g

private theorem actCont (k : G) :
    Continuous (fun p : Sheet ω => (⟨B.action.act p.val k⟩ : Sheet ω)) := by
  apply continuous_def.mpr
  intro W h U hu s hs g
  have e : (fun p : Sheet ω => (⟨B.action.act p.val k⟩ : Sheet ω)) ∘ slice ω s g =
      slice ω s (g*k) := by
    funext x
    simp [slice,B.action.act_mul]
  rw [← preimage_comp,e]
  exact h s hs _

private theorem openSlice (s : LocalSection B U hu) (hs : localForm B ω s = 0) (g : G) :
    IsOpenMap (slice ω s g) := by
  intro W hw V hv t ht k
  obtain ⟨f,hf,ef⟩ := FlatLocal.transitions ω s t hs ht
  let a (z : ↥(U ∩ V)) : U := ⟨z.val,z.property.1⟩
  let b (z : ↥(U ∩ V)) : V := ⟨z.val,z.property.2⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : IsOpenMap b := by
    intro A hA
    have e : b '' A = Subtype.val ⁻¹' (Subtype.val '' A) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,rfl⟩
      · rintro ⟨z,hz,he⟩
        exact ⟨z,hz,Subtype.ext he⟩
    rw [e]
    exact ((hu.inter hv).isOpenMap_subtype_val A hA).preimage continuous_subtype_val
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨x,hx,e⟩
  have ex : x.val = y.val := by rw [← over ω s g x,e,over]
  let z : ↥(U ∩ V) := ⟨x.val,x.property,ex.symm ▸ y.property⟩
  have ez : b z = y := Subtype.ext ex
  have eq (w) : slice ω t k (b w) = slice ω s (f w * k) (a w) := by
    simp only [slice,b,a,ef,B.action.act_mul]
  have eg : f z * k = g := by
    have h := congrArg Sheet.val ((eq z).symm.trans ((congrArg (slice ω t k) ez).trans e.symm))
    exact (API.uniqueAction B.toPrincipalBundle (s.toFun x) _ (B.proj_act _ g).symm).unique h rfl
  refine ⟨b '' ((a ⁻¹' W) ∩ {w | f w = f z}),?_,
    hb _ ((hw.preimage ha).inter (hf.isOpen_fiber _)),⟨z,⟨hx,rfl⟩,ez⟩⟩
  rintro _ ⟨w,⟨hw',he⟩,rfl⟩
  exact ⟨a w,hw',by rw [eq,show f w = f z from he,eg]⟩

private structure Index (A : Type u) where
  val : A

private instance : TopologicalSpace (Index G) := ⊥
private instance : DiscreteTopology (Index G) := ⟨rfl⟩

private theorem evenly (s : LocalSection B U hu) (hs : localForm B ω s = 0)
    (x : M) (hx : x ∈ U) : IsEvenlyCovered (π ω) x (Index G) := by
  have ho : IsOpen (π ω ⁻¹' U) := by
    intro V hv t ht g
    rw [← preimage_comp, show π ω ∘ slice ω t g = Subtype.val from funext (over ω t g)]
    exact hu.preimage continuous_subtype_val
  let F (z : U × Index G) : ↥(π ω ⁻¹' U) :=
    ⟨slice ω s z.2.val z.1,show π ω _ ∈ U by rw [over]; exact z.1.property⟩
  have base (z) : π ω (F z).val = z.1.val := over ω s _ _
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨a,⟨g⟩⟩ ⟨b,⟨k⟩⟩ e
      have ab : a = b := Subtype.ext ((base _).symm.trans
        ((congrArg (fun p => π ω p.val) e).trans (base _)))
      subst b
      have eg : g = k := (API.uniqueAction B.toPrincipalBundle (s.toFun a) _
        (B.proj_act _ k).symm).unique (congrArg (fun p => p.val.val) e) rfl
      rw [eg]
    · rintro ⟨⟨p⟩,hp⟩
      let a : U := ⟨B.proj p,hp⟩
      obtain ⟨g,eg,_⟩ := API.uniqueAction B.toPrincipalBundle (s.toFun a) p (s.projects a)
      exact ⟨(a,⟨g⟩),Subtype.ext (congrArg (fun q => (⟨q⟩ : Sheet ω)) eg)⟩
  have hc : Continuous F := continuous_prod_of_discrete_right.mpr fun g =>
    (cont ω s hs g.val).subtype_mk _
  have hop : IsOpenMap F := by
    intro A hA
    have e : F '' A = Subtype.val ⁻¹' (⋃ g : Index G,
        slice ω s g.val '' ((fun a => (a,g)) ⁻¹' A)) := by
      ext p
      constructor
      · rintro ⟨⟨a,g⟩,ha,rfl⟩
        exact mem_iUnion.mpr ⟨g,a,ha,rfl⟩
      · intro hp
        obtain ⟨g,a,ha,he⟩ := mem_iUnion.mp hp
        exact ⟨(a,g),ha,Subtype.ext he⟩
    rw [e]
    apply IsOpen.preimage continuous_subtype_val
    apply isOpen_iUnion
    intro g
    apply openSlice ω s hs g.val
    exact hA.preimage (continuous_id.prodMk continuous_const)
  let E := (Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen hc hop
  refine ⟨inferInstance,U,hx,hu,ho,E.symm,fun p => ?_⟩
  exact (base (E.symm p)).symm.trans (congrArg (fun q => π ω q.val) (E.apply_symm_apply p))

private def move (c : IsCoveringMap (π ω)) {x y : M}
    (a : Path.Homotopic.Quotient x y) (p : ↥(B.proj ⁻¹' {x})) : ↥(B.proj ⁻¹' {y}) :=
  let q := c.monodromy a ⟨⟨p.val⟩,p.property⟩
  ⟨q.val.val,q.property⟩

private theorem endpoint (c : IsCoveringMap (π ω)) {x y : M} (a : Path x y)
    (p : ↥(B.proj ⁻¹' {x})) (l : I → Sheet ω) (hl : Continuous l)
    (e : ∀ t, π ω (l t) = a t) (e0 : (l 0).val = p.val) :
    (move ω c (.mk a) p).val = (l 1).val := by
  have he : l 0 = (⟨p.val⟩ : Sheet ω) := by rw [← e0]
  exact congrArg Sheet.val (c.monodromy_eq_apply_one (γ := a)
    (e := ⟨⟨p.val⟩,p.property⟩) (Γ := ⟨l,hl⟩) (funext e) he)

private theorem equiv (c : IsCoveringMap (π ω)) {x y : M}
    (a : Path.Homotopic.Quotient x y) (p : ↥(B.proj ⁻¹' {x})) (g : G) :
    (move ω c a ⟨B.action.act p.val g,(B.proj_act _ _).trans p.property⟩).val =
    B.action.act (move ω c a p).val g := by
  obtain ⟨a⟩ := a
  let r : Sheet ω := ⟨p.val⟩
  have h : a 0 = π ω r := a.source.trans p.property.symm
  let l := c.liftPath a r h
  refine endpoint ω c a _ (fun t => ⟨B.action.act (l t).val g⟩)
    ((actCont ω g).comp l.continuous) (fun t => (B.proj_act _ _).trans ?_) ?_
  · exact congrFun (c.liftPath_lifts a r h) t
  · change B.action.act (l 0).val g = _
    rw [show l 0 = r from c.liftPath_zero ..]

open BParallel ConnectionCharts
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private horizontalTest from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9

private theorem liftContinuous (h : FlatLocal.Through ω) {D : Line.{u}}
    {x : ℝ → M} {y : ℝ → P} {a b : ℝ} (hx : PathOn D S x a b)
    (l : Lift D B ω x y a b) :
    ContinuousOn (fun t => (⟨y t⟩ : Sheet ω)) (Icc a b) := by
  induction hx with
  | point t => rw [Icc_self]; exact continuousOn_singleton _ _
  | @join a b c h₁ h₂ ih₁ ih₂ =>
    rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨ih₁ (l.restrict le_rfl h₁.le h₂.le (fun _ _ => rfl)),
      ih₂ (l.restrict h₁.le h₂.le le_rfl (fun _ _ => rfl))⟩
  | @single a b lt hx =>
    obtain ⟨f,hf,ef⟩ := hx
    intro t ht
    obtain ⟨U,hu,hp,s,_,hs⟩ := h (y t)
    have ft : f ⟨t⟩ ∈ U := (show B.proj (y t) = f ⟨t⟩ from (l.2 ht).trans (ef ht)) ▸ hp
    obtain ⟨w,hw,hm,ew⟩ := compress D.T ⟨t⟩ (f ⁻¹' U)
      ((hf _).1.preimage_mem_nhds (hu.mem_nhds ft))
    let up : ℝ ≃L[ℝ] Time.{u} := ContinuousLinearEquiv.ulift.symm
    let A (r : Time.{u}) : U := ⟨f (w r),hm r⟩
    have ha : IsSmooth D.T (openManifold S U hu) A :=
      smooth_to_open hu _ (smooth_comp hw hf) hm
    obtain ⟨i,j,ht',hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (up.continuous.continuousAt.eventually ew)
    let r := max a i
    let k := min b j
    have rk : r ≤ k := (max_le ht.1 ht'.1).trans (le_min ht.2 ht'.2)
    have ar : a ≤ r := le_max_left _ _
    have kb : k ≤ b := min_le_left _ _
    let z (v : ℝ) := s.toFun (A (up v))
    have lz : Lift D B ω x z r k := by
      constructor
      · rcases rk.eq_or_lt with e|e
        · rw [e]; exact .point _
        exact .single e ⟨_,smooth_comp ha s.smooth,fun _ _ => rfl,
          fun v _ u => horizontalTest ω s hs ha ⟨v⟩ u⟩
      · intro v hv
        have e : w (up v) = up v := sub (Icc_subset_Icc (le_max_right a i) (min_le_right b j) hv)
        exact (s.projects (A (up v))).trans ((congrArg f e).trans
          (ef (Icc_subset_Icc ar kb hv)).symm)
    have ly : Lift D B ω x y r k := l.restrict ar rk kb (fun _ _ => rfl)
    obtain ⟨g,eg,_⟩ := API.uniqueAction B.toPrincipalBundle (z r) (y r)
      ((lz.2 (left_mem_Icc.mpr rk)).trans (ly.2 (left_mem_Icc.mpr rk)).symm)
    have ey := BParallel.unique (equivariant lz g) ly eg
    have hc : Continuous A := continuous_iff_continuousAt.mpr fun v => (ha v).1
    apply ((cont ω s hs g).comp (hc.comp up.continuous)).continuousWithinAt.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with v hv hi
    exact congrArg (fun q => (⟨q⟩ : Sheet ω)) (ey
      ⟨max_le hv.1 hi.1,le_min hv.2 hi.2⟩).symm

/-- TOP06-5.10. The sheet topology makes all horizontal chart slices open.
Covering monodromy then gives transport directly on relative homotopy classes. -/
theorem result : resultType.{u} := by
  intro n d M G P _ _ _ _ S L H B ω flat
  have h := ((FlatLocal.result.{u,u} B).1 ω).1.mp flat
  have c : IsCoveringMap (π ω) := by
    intro x
    obtain ⟨p,he⟩ := GaugeData.frame B x
    obtain ⟨U,hu,hp,s,_,hs⟩ := h p
    exact (evenly ω s hs x (he ▸ hp)).to_isEvenlyCovered_preimage
  have refl (x : M) : move ω c (.refl x) = id := by
    funext p
    exact Subtype.ext (congrArg (fun q => q.val.val)
      (congrFun (c.monodromy_refl (x := x)) ⟨⟨p.val⟩,p.property⟩))
  have trans {x y z : M} (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z)
      (p : ↥(B.proj ⁻¹' {x})) : move ω c (a.trans b) p = move ω c b (move ω c a p) :=
    Subtype.ext (congrArg (fun q => q.val.val)
      (c.monodromy_trans_apply a b ⟨⟨p.val⟩,p.property⟩))
  refine ⟨fun {_ _} => move ω c,refl,@trans,?_,?_,?_,?_⟩
  · intro x y a p
    change move ω c a.symm (move ω c a p) = p
    rw [← trans,Path.Homotopic.Quotient.trans_symm,refl]; rfl
  · exact fun a p g => equiv ω c a p g
  · intro U hu s hs x y a ha p g e
    exact endpoint ω c a p (fun t => slice ω s g ⟨a t,ha t⟩)
      ((cont ω s hs g).comp (a.continuous.subtype_mk ha)) (fun t => over ω s g _) e.symm
  · intro D x y a f ef hf p q
    have endpt (z : ℝ → P) (l : Lift D B ω f z 0 1) (e : z 0 = p.val) :
        (move ω c (.mk a) p).val = z 1 :=
      endpoint ω c a p (fun t => ⟨z t⟩)
        (continuousOn_iff_continuous_domRestrict.mp (liftContinuous ω h hf l))
        (fun t => (l.2 t.property).trans (ef t)) e
    constructor
    · rintro ⟨z,l,e,rfl⟩
      exact endpt z l e
    · intro e
      obtain ⟨z,l,ez⟩ := existence B ω hf p.val (p.property.trans (a.source.symm.trans (ef 0).symm))
      exact ⟨z,l,ez,(endpt z l ez).symm.trans e⟩

end JointTopology.Bundles.FlatTransport
