import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHolonomy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReconstruct

noncomputable section
namespace JointTopology.Bundles.Classification
open SmoothManifolds FormData GaugeData Holonomy Specs.Geo0702.Core.Principal P202Specs.Topology
open Geo0701.Specs.UniversalDeck ConnectionCharts
open private subdivide from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHolonomy
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private horizontalTest from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9
open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u
variable {n d : ℕ} {M G P Q : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace Q]
    {S : Manifold n .euclidean M} {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {C : SmoothPrincipalBundle S L H Q}
    {ω : Connection B} {η : Connection C} {b x y : M}
    {p : Mark B b} {q : Mark C b} {ρ τ : Pi1 M b →* G}
open Path.Homotopic.Quotient
open Specs.Geo0702.Holonomy.PrincipalDifferential
open private ev_zero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_9

private def Law (T : Transport ω) (p : Mark B b) (ρ : Pi1 M b →* G) :=
  ∀ γ, (T.move (pathClass γ) p).val = B.action.act p.val (ρ γ)⁻¹

private theorem comparePath {T : Transport ω} (h : Law T p ρ)
    (a c : PathClass b x) :
    (T.move a p).val = B.action.act (T.move c p).val (ρ (ofClass (a.trans c.symm)))⁻¹ := by
  let g := (ρ (ofClass (a.trans c.symm)))⁻¹
  have e : T.move (a.trans c.symm) p =
      (⟨B.action.act p.val g,(B.proj_act _ _).trans p.property⟩ : Mark B b) :=
    Subtype.ext (h (ofClass (a.trans c.symm)))
  have k := T.trans (a.trans c.symm) c p
  rw [trans_assoc,symm_trans,trans_refl,e] at k
  rw [k,T.equiv]

private theorem coordsExist (T : Transport ω) (p : Mark B b) (r : P) :
    ∃ (a : PathClass b (B.proj r)) (g : G), B.action.act (T.move a p).val g = r := by
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let a : PathClass b (B.proj r) := .mk (PathConnectedSpace.somePath _ _)
  exact ⟨a,(API.uniqueAction B.toPrincipalBundle _ _ (T.move a p).property).exists⟩

private def Matches (T : Transport ω) (V : Transport η) (p : Mark B b) (q : Mark C b)
    (f : P → Q) := ∀ {x : M} (a : PathClass b x) (g : G),
      f (B.action.act (T.move a p).val g) = C.action.act (V.move a q).val g

-- The change between two paths to one endpoint is the same in both bundles.
private theorem matchExists {T : Transport ω} {V : Transport η}
    (h : Law T p ρ) (k : Law V q ρ) : ∃ f, Matches T V p q f := by
  choose c g e using coordsExist T p
  let f (r : P) := C.action.act (V.move (c r) q).val (g r)
  have aux (r : P) {z : M} (a : PathClass b z) (t : G) (ez : B.proj r = z)
      (er : B.action.act (T.move a p).val t = r) :
      f r = C.action.act (V.move a q).val t := by
    subst z
    have u := e r
    rw [comparePath h (c r) a,B.action.act_mul] at u
    have w := (API.uniqueAction B.toPrincipalBundle _ _ (T.move a p).property).unique u er
    unfold f
    rw [comparePath k (c r) a,C.action.act_mul,w]
  exact ⟨f,fun a t => aux _ a t ((B.proj_act _ _).trans (T.move a p).property) rfl⟩

variable {T : Transport ω} {V : Transport η} {f : P → Q}

private theorem overBase (h : Matches T V p q f) (r : P) : C.proj (f r) = B.proj r := by
  obtain ⟨a,g,e⟩ := coordsExist T p r
  rw [← e,h a g,C.proj_act,B.proj_act]
  exact (V.move a q).property.trans (T.move a p).property.symm

private theorem equiv (h : Matches T V p q f) (r : P) (t : G) :
    f (B.action.act r t) = C.action.act (f r) t := by
  obtain ⟨a,g,e⟩ := coordsExist T p r
  rw [← e,B.action.act_mul,h a g,h a (g*t),C.action.act_mul]

private theorem inverse {i : Q → P} (h : Matches T V p q f) (k : Matches V T q p i) :
    Function.LeftInverse i f := by
  intro r
  obtain ⟨a,g,e⟩ := coordsExist T p r
  rw [← e,h a g,k a g]

private theorem commutes (h : Matches T V p q f) (a : PathClass x y)
    (r : Mark B x) (w : Mark C x) (e : f r.val = w.val) :
    f (T.move a r).val = (V.move a w).val := by
  rcases r with ⟨r,rfl⟩
  obtain ⟨c,g,eg⟩ := coordsExist T p r
  have er : (⟨r,rfl⟩ : Mark B (B.proj r)) =
      ⟨B.action.act (T.move c p).val g,(B.proj_act _ _).trans (T.move c p).property⟩ :=
    Subtype.ext eg.symm
  have ew : w = ⟨C.action.act (V.move c q).val g,
      (C.proj_act _ _).trans (V.move c q).property⟩ :=
    Subtype.ext (e.symm.trans ((congrArg f eg.symm).trans (h c g)))
  rw [er,ew,T.equiv,V.equiv,← T.trans,← V.trans,h]
private theorem through (h : IsFlat B ω) (r : Mark B x) :
    ∃ (U : Set M) (hu : IsOpen U) (hx : x ∈ U) (s : LocalSection B U hu),
      s.toFun ⟨x,hx⟩ = r.val ∧ localForm B ω s = 0 := by
  rcases r with ⟨r,rfl⟩
  exact ((FlatLocal.result.{u,u} B).1 ω).1.mp h r

private theorem shrink {U W : Set M} {hu : IsOpen U} (hw : IsOpen W)
    (sub : W ⊆ U) (s : LocalSection B U hu) (hs : localForm B ω s = 0) :
    ∃ t : LocalSection B W hw, localForm B ω t = 0 ∧
      ∀ z, t.toFun z = s.toFun ⟨z.val,sub z.property⟩ := by
  let a (z : W) : U := ⟨z.val,sub z.property⟩
  have ha : IsSmooth (openManifold S W hw) (openManifold S U hu) a :=
    smooth_to_open hu _ (exists_openSubset_smoothManifold S _ hw).choose_spec.2.2
      (fun z => sub z.property)
  refine ⟨⟨fun z => s.toFun (a z),fun z => s.projects (a z),smooth_comp ha s.smooth⟩,?_,fun _ => rfl⟩
  apply ev_ext (L := L)
  intro z v
  exact (ev_pull (L := L) (smooth_comp ha s.smooth) ω.form z v).trans
    ((horizontalTest ω s hs ha z v).trans (ev_zero (L := L) z v).symm)

private theorem chartEnd {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu)
    (hs : localForm B ω s = 0) (T : Transport ω) (a : Path x y)
    (ha : ∀ t, a t ∈ U) (r : Mark B x) (hx : x ∈ U) (hy : y ∈ U)
    (e : s.toFun ⟨x,hx⟩ = r.val) :
    (T.move (.mk a) r).val = s.toFun ⟨y,hy⟩ := by
  rw [T.chart s hs a ha r 1,B.action.act_one]
  · exact congrArg s.toFun (Subtype.ext a.target)
  · rw [B.action.act_one,← e]
    exact congrArg s.toFun (Subtype.ext a.source.symm)

-- Restrict two horizontal sections to the open path component of their overlap.
private theorem paired (h : Matches T V p q f) (hω : IsFlat B ω) (hη : IsFlat C η) :
    ∃ D : Cover B M, FlatLocal.ZeroForms ω D ∧
      ∀ i, ∃ t : LocalSection C (D.U i) (D.op i), localForm C η t = 0 ∧
        t.toFun = f ∘ (D.s i).toFun := by
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have aux (z : M) : ∃ (W : Set M) (hw : IsOpen W), z ∈ W ∧
      ∃ s : LocalSection B W hw, localForm B ω s = 0 ∧
        ∃ t : LocalSection C W hw, localForm C η t = 0 ∧ t.toFun = f ∘ s.toFun := by
    let r := frame B z
    let w : Mark C z := ⟨f r.val,(overBase h _).trans r.property⟩
    obtain ⟨U,hu,hz,s,es,hs⟩ := through hω r
    obtain ⟨A,ha,hy,t,et,ht⟩ := through hη w
    let W := pathComponentIn (U ∩ A) z
    have hw : IsOpen W := (hu.inter ha).pathComponentIn z
    have sub : W ⊆ U ∩ A := pathComponentIn_subset
    obtain ⟨s',hs',es'⟩ := shrink hw (fun _ hy => (sub hy).1) s hs
    obtain ⟨t',ht',et'⟩ := shrink hw (fun _ hy => (sub hy).2) t ht
    refine ⟨W,hw,mem_pathComponentIn_self ⟨hz,hy⟩,s',hs',t',ht',?_⟩
    funext y
    obtain ⟨a,ea⟩ := y.property
    rw [Function.comp_apply,es',et',← chartEnd s hs T a (fun i => (ea i).1) r hz _ es,
      ← chartEnd t ht V a (fun i => (ea i).2) w hy _ et]
    exact (commutes h _ r w rfl).symm
  choose W hw hz s hs t ht et using aux
  exact ⟨⟨W,hw,fun i => ⟨i,hz i⟩,s⟩,hs,fun i => ⟨t i,ht i,et i⟩⟩

private theorem smoothMatch (h : Matches T V p q f) (hω : IsFlat B ω) (hη : IsFlat C η) :
    IsSmooth B.totalManifold C.totalManifold f := by
  obtain ⟨D,_,ht⟩ := paired h hω hη
  intro r
  obtain ⟨z,ez⟩ := localParam D r
  obtain ⟨t,_,et⟩ := ht z.i
  apply manifoldContDiffAt_congr
    (smoothChangeOfSection C _ (smooth_comp z.ha t.smooth) _ z.hg r)
  filter_upwards [ez] with y ey
  symm
  rw [et,Function.comp_apply,← equiv h]
  exact congrArg f ey.symm

private theorem pullZero (hf : IsSmooth B.totalManifold C.totalManifold f)
    (e : ω.form = vectorPullback f hf η.form)
    {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu) (t : LocalSection C U hu)
    (et : t.toFun = f ∘ s.toFun) (ht : localForm C η t = 0) :
    localForm B ω s = 0 := by
  rw [← ht]
  unfold localForm
  rw [e]
  have aux {g : U → Q} (hg : IsSmooth (openManifold S U hu) C.totalManifold g)
      (eg : g = f ∘ s.toFun) :
      vectorPullback s.toFun s.smooth (vectorPullback f hf η.form) =
        vectorPullback g hg η.form := by
    subst g
    apply ev_ext (L := L)
    intro z v
    rw [ev_pull,ev_pull,ev_pull]
    exact congrArg (ev (L := L) η.form _) (chain s.smooth hf z v)
  exact aux t.smooth et

private theorem matchForm (h : Matches T V p q f) (hω : IsFlat B ω) (hη : IsFlat C η)
    (hf : IsSmooth B.totalManifold C.totalManifold f) :
    vectorPullback f hf η.form = ω.form := by
  obtain ⟨D,hd,ht⟩ := paired h hω hη
  obtain ⟨α,e⟩ := pull C B f hf (equiv h) η
  have he : α = ω := by
    apply ((connection B D).2 _ ((connection B D).1 ω)).unique _ (fun _ => rfl)
    intro i
    obtain ⟨t,k,et⟩ := ht i
    rw [hd i]
    exact pullZero hf e (D.s i) t et k
  rw [← e,he]

private theorem marked (hw : IsFlat B ω) (he : IsFlat C η)
    (hr : Represents ω p ρ) (ht : Represents η q τ) :
    (∃ F, IsMarkedFlatIso B C ω η p q F) ↔ ρ = τ := by
  constructor
  · rintro ⟨F,hF⟩
    exact Holonomy.invariant ω η p q F hF ρ τ hr ht
  rintro rfl
  obtain ⟨T,hT⟩ := hr
  obtain ⟨V,hV⟩ := ht
  obtain ⟨f,hf⟩ := matchExists (T := T) (V := V) (p := p) (q := q) (ρ := ρ) hT hV
  obtain ⟨g,hg⟩ := matchExists (T := V) (V := T) (p := q) (q := p) (ρ := ρ) hV hT
  have sf := smoothMatch hf hw he
  have sg := smoothMatch hg he hw
  let E : P ≃ₜ Q := ⟨⟨f,g,inverse hf hg,inverse hg hf⟩,
    continuous_iff_continuousAt.mpr (fun r => (sf r).1),
    continuous_iff_continuousAt.mpr (fun r => (sg r).1)⟩
  let F : SmoothPrincipalIso B C := ⟨⟨E,overBase hf,equiv hf⟩,sf,sg⟩
  refine ⟨F,⟨hw,he,matchForm hf hw he sf⟩,?_⟩
  have e := hf (.refl b) 1
  rw [T.refl,V.refl,B.action.act_one,C.action.act_one] at e
  exact e

private theorem unmarked (hw : IsFlat B ω) (he : IsFlat C η)
    (hr : Represents ω p ρ) (ht : Represents η q τ) :
    (∃ F, IsFlatIso B C ω η F) ↔ Conjugate ρ τ := by
  constructor
  · rintro ⟨F,hF⟩
    let r : Mark C b := ⟨_,(F.over_base p.val).trans p.property⟩
    obtain ⟨σ,hs,_⟩ := Holonomy.existence η r he
    have e := (marked hw he hr hs).mp ⟨F,hF,rfl⟩
    obtain ⟨a,ea,_⟩ := API.uniqueAction C.toPrincipalBundle _ _ (r.property.trans q.property.symm)
    subst σ
    exact ⟨a,Holonomy.change η r he a q ea.symm ρ τ hs ht⟩
  · rintro ⟨a,ha⟩
    let r : Mark B b := ⟨_,(B.proj_act p.val a).trans p.property⟩
    obtain ⟨σ,hs,_⟩ := Holonomy.existence ω r hw
    have e : σ = τ := MonoidHom.ext fun γ =>
      (Holonomy.change ω p hw a r rfl ρ σ hr hs γ).trans (ha γ).symm
    obtain ⟨F,hF,_⟩ := (marked hw he hs ht).mpr e
    exact ⟨F,hF⟩

private theorem transfer (he : IsFlat C η) (F : SmoothPrincipalIso B C) :
    ∃ ω : Connection B, IsFlatIso B C ω η F := by
  obtain ⟨ω,e⟩ := pull C B F.toHomeomorph F.smooth_toFun F.equivariant η
  refine ⟨ω,((FlatLocal.result.{u,u} B).1 ω).1.mpr ?_,he,e.symm⟩
  intro r
  obtain ⟨U,hu,hx,t,et,ht⟩ := through he
    (⟨F.toHomeomorph r,F.over_base r⟩ : Mark C (B.proj r))
  let s : LocalSection B U hu := {
    toFun := fun z => F.toHomeomorph.symm (t.toFun z)
    projects := fun z => by
      rw [← F.over_base,F.toHomeomorph.apply_symm_apply,t.projects]
    smooth := smooth_comp t.smooth F.smooth_invFun }
  refine ⟨U,hu,hx,s,?_,pullZero F.smooth_toFun e s t ?_ ht⟩
  · change F.toHomeomorph.symm (t.toFun _) = _
    rw [et,F.toHomeomorph.symm_apply_apply]
  · funext z
    exact (F.toHomeomorph.apply_symm_apply _).symm

private def asGauge (F : SmoothPrincipalIso B B) : gaugeGroup B :=
  ⟨F.toHomeomorph.toEquiv,F.smooth_toFun,F.smooth_invFun,F.over_base,F.equivariant⟩

private def asIso (g : gaugeGroup B) : SmoothPrincipalIso B B :=
  ⟨⟨⟨g.val,continuous_iff_continuousAt.mpr (fun r => (g.property.1 r).1),
    continuous_iff_continuousAt.mpr (fun r => (g.property.2.1 r).1)⟩,
    g.property.2.2.1,g.property.2.2.2⟩,g.property.1,g.property.2.1⟩

open JointTopology.Homotopy.HCover
open P202.Topology.SubgroupCoverConstruction
-- Subdivide upstairs, where the point represented by group coordinate one
-- is a horizontal section on each sheet.
private theorem sheetMove (s : Reconstruction.Sheets b) (D : Cover B (Total b))
    (F : Total b × G → P) (hp : ∀ z g, B.proj (F (z,g)) = projection b z)
    (hu : ∀ i, D.U i = s.cover.U i)
    (hs : ∀ i (x : D.U i), (D.s i).toFun x = F ((s.e i).symm x.val,1))
    (hz : FlatLocal.ZeroForms ω D) (T : Transport ω)
    (hc : Continuous (projection b)) {i j : Total b} (a : Path i j) :
    (T.move (.mk (a.map hc)) ⟨F (i,1),hp i 1⟩).val = F (j,1) := by
  let π : C(Total b,M) := ⟨projection b,hc⟩
  let R {r t : Total b} (c : PathClass r t) :=
    (T.move (c.map π) ⟨F (r,1),hp r 1⟩).val = F (t,1)
  suffices R (.mk a) from this
  refine subdivide (fun z => (s.e z).source) (fun z => (s.e z).open_source) s.mem
    (@R) ?_ ?_ ?_ _
  · intro r
    change (T.move (.refl (projection b r)) _).val = _
    rw [T.refl]; rfl
  · rintro r t u ⟨c⟩ ⟨d⟩ h k
    have e : T.move (.mk (c.map hc)) ⟨F (r,1),hp r 1⟩ =
        (⟨F (t,1),hp t 1⟩ : Mark B (projection b t)) := Subtype.ext h
    change (T.move (.mk ((c.trans d).map hc)) _).val = _
    rw [Path.map_trans]
    change (T.move ((mk (c.map hc)).trans (mk (d.map hc))) _).val = _
    rw [T.trans,e]
    exact k
  · intro r t c z h
    have inside (y : Total b) (hy : y ∈ (s.e z).source) : projection b y ∈ D.U z := by
      rw [hu,s.eqn z]
      exact (s.e z).map_source hy
    have formula (y : Total b) (hy : y ∈ (s.e z).source) :
        (D.s z).toFun ⟨projection b y,inside y hy⟩ = F (y,1) := by
      rw [hs]
      change F ((s.e z).symm (projection b y),1) = _
      rw [s.eqn z,(s.e z).left_inv hy]
    have hr : r ∈ (s.e z).source := c.source ▸ h 0
    have ht : t ∈ (s.e z).source := c.target ▸ h 1
    exact (chartEnd (D.s z) (hz z) T (c.map hc) (fun l => inside _ (h l))
      ⟨_,hp r 1⟩ (inside r hr) (inside t ht) (formula r hr)).trans (formula t ht)

private theorem realize (S : Manifold n .euclidean M) (H : LieStructure L)
    (b : M) (ρ : Pi1 M b →* G) :
    ∃ (P : Type u) (t : TopologicalSpace P), let := t
    ∃ (B : SmoothPrincipalBundle S L H P) (ω : Connection B) (p : Mark B b)
      (F : Total b × G → P), IsFlat B ω ∧ Represents ω p ρ ∧
      Topology.IsQuotientMap F ∧ p.val = F ((distinguished b).val,1) ∧
      (∀ q g, B.proj (F (q,g)) = projection b q) ∧
      (∀ q g h, B.action.act (F (q,g)) h = F (q,g*h)) ∧
      (∀ q g r h, F (q,g) = F (r,h) ↔ ∃ γ : Pi1 M b, Spec.prepend γ q = r ∧ ρ γ * g = h) := by
  obtain ⟨_,s,P,t,B,_,F,r,ω,D,_,hm,ho,hp,ha,_,hu,hs,_,hw,hz,er,pr,endpt⟩ :=
    Reconstruction.result S H b ρ
  let := t
  subst r
  let p : Mark B b := ⟨_,pr⟩
  obtain ⟨_,⟨T,_⟩,_⟩ := Holonomy.existence ω p hw
  refine ⟨P,t,B,ω,p,F,hw,⟨T,?_⟩,hm,rfl,hp,ha,ho⟩
  intro γ
  rw [← endpt]
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have hsemi := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected S
  have hc : Continuous (projection b) := endpoint_continuous ⊥ hsemi
  have aux (a : PathClass b b) :
      (T.move a p).val = F (SubgroupCover.mkClass ⊥ a,1) := by
    obtain ⟨a⟩ := a
    obtain ⟨cont,h0,h1,_⟩ := prefixLift M hsemi b b ⊥ a
    let c : Path (distinguished b).val (SubgroupCover.mk ⊥ a) :=
      ⟨⟨_,cont⟩,h0,h1⟩
    have e : c.map hc = a := by ext l; rfl
    have k := sheetMove s D F hp hu hs hz T hc c
    rw [e] at k
    exact k
  rw [aux]
  change _ = F (Spec.prepend γ (SubgroupCover.mkClass ⊥ (.refl b)),1)
  rw [prependClass,trans_refl]

theorem result : resultType.{u} := by
  intro n d M G _ _ _ _ S L H b
  refine ⟨realize S H b,?_⟩
  intro P _ B p
  refine ⟨fun ω => Holonomy.existence ω p,?_,?_⟩
  · intro ω η ρ τ hw he hr ht
    rw [← marked hw he hr ht,← unmarked hw he hr ht]
    constructor
    · constructor
      · rintro ⟨g,hg⟩
        exact ⟨asIso g.val,⟨hw,he,hg⟩,g.property⟩
      · rintro ⟨F,hF,e⟩
        exact ⟨⟨asGauge F,e⟩,hF.2.2⟩
    · constructor
      · rintro ⟨g,hg⟩
        exact ⟨asIso g,hw,he,hg⟩
      · rintro ⟨F,hF⟩
        exact ⟨asGauge F,hF.2.2⟩
  · intro Q _ C q η τ he ht
    refine ⟨fun ω ρ hw hr => ⟨marked hw he hr ht,unmarked hw he hr ht⟩,?_,?_⟩
    · constructor
      · rintro ⟨ω,hw,hr⟩
        obtain ⟨F,_,e⟩ := (marked hw he hr ht).mpr rfl
        exact ⟨F,e⟩
      · rintro ⟨F,e⟩
        obtain ⟨ω,hF⟩ := transfer he F
        obtain ⟨ρ,hr,_⟩ := Holonomy.existence ω p hF.1
        have eq := (marked hF.1 he hr ht).mp ⟨F,hF,e⟩
        exact ⟨ω,hF.1,eq ▸ hr⟩
    · constructor
      · rintro ⟨ω,ρ,hw,hr,k⟩
        obtain ⟨F,_⟩ := (unmarked hw he hr ht).mpr k
        exact ⟨F⟩
      · rintro ⟨F⟩
        obtain ⟨ω,hF⟩ := transfer he F
        obtain ⟨ρ,hr,_⟩ := Holonomy.existence ω p hF.1
        exact ⟨ω,ρ,hF.1,hr,(unmarked hF.1 he hr ht).mp ⟨F,hF⟩⟩

end JointTopology.Bundles.Classification
