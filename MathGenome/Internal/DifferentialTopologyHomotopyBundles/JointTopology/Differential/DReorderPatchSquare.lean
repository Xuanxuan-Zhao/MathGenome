import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderPatchSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.Reorder.Sort
open HandleData SurgeryData Set Filter Topology SmoothManifolds C3_1
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d}
namespace Patchwork
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open Surgery TraceCharts.Prepared
set_option maxHeartbeats 500000
variable {W X Y Z : Body.{u} (d+1)} {K H : Set X.X} {i : X.X → Y.X} {j : X.X → W.X}

lemma Clean.post (h : Clean X Y i K) {T : Type} [TopologicalSpace T] {P : Plots T}
    {f : T → X.X} (hf : openProduct P (charts X.smooth) f)
    (hs : ∀ p, f p ∉ K) : openProduct P (charts Y.smooth) (i ∘ f) := by
  refine ⟨⟨h.emb.comp hf.1.isEmbedding,?_⟩,fun _ n s g x _ =>
    (hf.2 _ n s g x rfl).trans (h.sm _ (hs _) n s (f ∘ g) x rfl)⟩
  obtain ⟨V,hv,e⟩ := h.emb.isInducing.isOpen_iff.mp hf.1.isOpen_range
  rw [range_comp,show i '' range f = V ∩ i '' Kᶜ from ?_]
  · exact hv.inter h.op
  ext y
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨show f p ∈ i ⁻¹' V by rw [e]; exact mem_range_self _,⟨_,hs p,rfl⟩⟩
  rintro ⟨hy,x,_,rfl⟩
  exact ⟨x,by rw [← e]; exact hy,rfl⟩

variable {T : Type u} [TopologicalSpace T] {f : Y.X → T} {g : W.X → T}

namespace UnionSquare
variable (s : UnionSquare i j f g) (a : Clean X Y i K) (b : Clean X W j H)
include s

lemma flip : UnionSquare j i g f := by
  refine ⟨s.right,s.left,fun z => (s.cover z).symm,fun x => (s.eq x).symm,?_⟩
  intro w y e
  obtain ⟨x,u,v⟩ := s.meet _ _ e.symm
  exact ⟨x,v,u⟩

include b in
lemma op [T2Space T] [CompactSpace W.X] :
    IsOpen (f '' (i '' H)ᶜ) := by
  have he : f '' (i '' H)ᶜ = (g '' (j '' Hᶜ)ᶜ)ᶜ := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩ ⟨w,hw,eq⟩
      obtain ⟨x,rfl,rfl⟩ := s.meet _ _ eq.symm
      exact hw ⟨x,fun hx => hy ⟨x,hx,rfl⟩,rfl⟩
    intro hz
    obtain ⟨y,rfl⟩ : z ∈ range f := by
      rcases s.cover z with h|⟨w,rfl⟩
      · exact h
      obtain ⟨x,_,rfl⟩ := not_not.mp (show ¬ w ∉ j '' Hᶜ from fun e => hz ⟨w,e,rfl⟩)
      exact ⟨_,s.eq x⟩
    refine ⟨y,?_,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact hz ⟨_,fun e => (b.emb.injective.mem_set_image.mp e) hx,(s.eq x).symm⟩
  rw [he]
  exact (b.op.isClosed_compl.isCompact.image s.right.continuous).isClosed.isOpen_compl

include a b in
lemma coverGood (dis : Disjoint K H) (z : T) :
    z ∈ f '' (i '' H)ᶜ ∨ z ∈ g '' (j '' K)ᶜ := by
  rcases s.cover z with ⟨y,rfl⟩|⟨w,rfl⟩
  · by_cases h : y ∈ i '' H
    · obtain ⟨x,hx,rfl⟩ := h
      exact Or.inr ⟨_,fun e => disjoint_right.mp dis hx (b.emb.injective.mem_set_image.mp e),
        (s.eq x).symm⟩
    exact Or.inl ⟨y,h,rfl⟩
  by_cases h : w ∈ j '' K
  · obtain ⟨x,hx,rfl⟩ := h
    exact Or.inl ⟨_,fun e => disjoint_left.mp dis hx (a.emb.injective.mem_set_image.mp e),s.eq x⟩
  exact Or.inr ⟨w,h,rfl⟩

include a b in
lemma bd {y w} (hy : y ∉ i '' H) (hw : w ∉ j '' K) (e : f y = g w) :
    y ∈ boundary Y.smooth ↔ w ∈ boundary W.smooth := by
  obtain ⟨x,rfl,rfl⟩ := s.meet _ _ e
  exact (a.bd x (fun h => hw ⟨_,h,rfl⟩)).trans (b.bd x (fun h => hy ⟨_,h,rfl⟩)).symm

include a b in
lemma agree {n : ℕ} {U : Set (ModelData.Euclidean n)} {y : U → Y.X} {w : U → W.X}
    {p : U} (hy : y p ∉ i '' H) (hw : w p ∉ j '' K)
    (e : f ∘ y =ᶠ[𝓝 p] g ∘ w) (cy : charts Y.smooth U y p) : charts W.smooth U w p := by
  classical
  obtain ⟨x,hx,_⟩ := s.meet (y p) (w p) e.eq_of_nhds
  have ex (t) : ∃ l, f (y t) = g (w t) → i l = y t ∧ j l = w t := by
    by_cases h : f (y t) = g (w t)
    · obtain ⟨l,u⟩ := s.meet _ _ h
      exact ⟨l,fun _ => u⟩
    exact ⟨x,fun e => (h e).elim⟩
  choose l hl using ex
  have ei : i ∘ l =ᶠ[𝓝 p] y := e.mono fun t h => (hl t h).1
  have ej : j ∘ l =ᶠ[𝓝 p] w := e.mono fun t h => (hl t h).2
  have ha := a.sm (l p) (fun h => hw ⟨_,h,ej.eq_of_nhds⟩)
  have hb := b.sm (l p) (fun h => hy ⟨_,h,ei.eq_of_nhds⟩)
  exact (DGlue.chartsCongr W.smooth ej).mp ((hb n U l p rfl).mp
    ((ha n U l p rfl).mpr ((DGlue.chartsCongr Y.smooth ei).mpr cy)))
end UnionSquare

def Lift (Y : Body.{u} (d+1)) (f : Y.X → T) (V : Set Y.X) : Plots T :=
  fun U l p => ∃ y, y p ∉ V ∧ charts Y.smooth U y p ∧ f ∘ y =ᶠ[𝓝 p] l

lemma chart {V : Set Y.X} {Q : Plots T} {B : Set T} (hf : IsEmbedding f)
    (op : IsOpen (f '' Vᶜ)) (hq : ∀ {m} {U : Set (ModelData.Euclidean m)} (l : U → T)
      (p : U), l p ∈ f '' Vᶜ → (Q U l p ↔ Lift Y f V U l p))
    (hb : ∀ y ∉ V, f y ∈ B ↔ y ∈ boundary Y.smooth) (z : T) (hz : z ∈ f '' Vᶜ) :
    MarkedAt (d+1) Q B z := by
  obtain ⟨x,hx,rfl⟩ := hz
  let : Nonempty Y.X := ⟨x⟩
  have ov : IsOpen Vᶜ := by
    simpa [Set.preimage_image_eq _ hf.injective] using op.preimage hf.continuous
  have oe : IsOpenEmbedding ((Vᶜ : Set Y.X).domRestrict f) :=
    ⟨hf.comp IsEmbedding.subtypeVal,by rwa [Set.range_domRestrict]⟩
  let e : OpenPartialHomeomorph Y.X T := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hf.injective.injOn.toPartialEquiv f Vᶜ) hf.continuous.continuousOn oe.isOpenMap ov
  obtain ⟨c,hc,ht,he,_⟩ := DGlue.standard Y.smooth x
  have hx' : x ∈ e.source := hx
  refine ⟨e.symm.trans c,⟨e.map_source hx',?_⟩,?_,?_⟩
  · change e.symm (e x) ∈ c.source
    rwa [e.left_inv hx']
  · intro m U l p h
    have hs : l p ∈ e.target := h.1
    have hy : e.symm (l p) ∈ c.source := h.2
    refine (hq l p hs).trans ?_
    constructor
    · rintro ⟨y,hn,cy,eq⟩
      have cl : ContinuousAt l p := (hf.continuous.continuousAt.comp cy.1).congr eq
      have ey : e.symm ∘ l =ᶠ[𝓝 p] y := by
        filter_upwards [eq,cl.eventually (e.open_target.eventually_mem hs)] with t a b
        exact hf.injective ((e.right_inv b).trans a.symm)
      exact ⟨cl,((ht U _ p hy).mp ((DGlue.chartsCongr Y.smooth ey).mpr cy)).2⟩
    rintro ⟨cl,gl⟩
    refine ⟨e.symm ∘ l,e.map_target hs,(ht U _ p hy).mpr
      ⟨(e.symm.continuousAt hs).comp cl,gl⟩,?_⟩
    exact (cl.eventually (e.open_target.eventually_mem hs)).mono fun _ h => e.right_inv h
  intro y hy
  have h := hb _ (e.map_target hy.1)
  rw [show f (e.symm y) = y from e.right_inv hy.1] at h
  exact h.trans (he _ hy.2)

namespace UnionSquare
variable (s : UnionSquare i j f g) (a : Clean X Y i K) (b : Clean X W j H)
include s a b

lemma lifts {n} {U : Set (ModelData.Euclidean n)} (l : U → T) (p : U)
    (h : l p ∈ f '' (i '' H)ᶜ) (hg : Lift W g (j '' K) U l p) :
    Lift Y f (i '' H) U l p := by
  obtain ⟨w,hw,cw,ew⟩ := hg
  obtain ⟨y,hy,eq⟩ := h
  obtain ⟨x,hx,hx'⟩ := s.meet y (w p) (eq.trans ew.eq_of_nhds.symm)
  have hh : w p ∈ j '' Hᶜ := ⟨x,fun h => hy ⟨x,h,hx⟩,hx'⟩
  have ex (t) : ∃ r, w t ∈ j '' Hᶜ → j r = w t := by
    by_cases u : w t ∈ j '' Hᶜ
    · obtain ⟨r,_,hr⟩ := u; exact ⟨r,fun _ => hr⟩
    exact ⟨x,fun e => (u e).elim⟩
  choose r hr using ex
  have e : f ∘ i ∘ r =ᶠ[𝓝 p] g ∘ w :=
    (cw.1.eventually (b.op.eventually_mem hh)).mono fun t h =>
      (s.eq _).trans (congrArg g (hr t h))
  have hy' : i (r p) ∉ i '' H := by
    rw [show i (r p) = y from s.left.injective (e.eq_of_nhds.trans
      (ew.eq_of_nhds.trans eq.symm))]
    exact hy
  exact ⟨i ∘ r,hy',s.flip.agree b a hw hy' e.symm cw,e.trans ew⟩

lemma edgeIff (y) (hy : y ∉ i '' H) :
    f y ∈ Edge Y f (i '' H) ∪ Edge W g (j '' K) ↔ y ∈ boundary Y.smooth := by
  constructor
  · rintro (⟨w,⟨h,_⟩,e⟩|⟨w,⟨h,u⟩,e⟩)
    · exact s.left.injective e ▸ h
    exact (s.bd a b hy u e.symm).mpr h
  exact fun h => Or.inl ⟨y,⟨h,hy⟩,rfl⟩

lemma smooth [T2Space T] [SecondCountableTopology T] [CompactSpace Y.X] [CompactSpace W.X]
    (dis : Disjoint K H) :
    ∃ S : Manifold (d+1) .halfSpace T,
      Clean Y ⟨T,.halfSpace,S⟩ f (i '' H) ∧ Clean W ⟨T,.halfSpace,S⟩ g (j '' K) ∧
      boundary S = Edge Y f (i '' H) ∪ Edge W g (j '' K) := by
  let Q : Plots T := fun U l p => Lift Y f (i '' H) U l p ∨ Lift W g (j '' K) U l p
  let B := Edge Y f (i '' H) ∪ Edge W g (j '' K)
  have t : TestedCover (d+1) Q B := by
    intro z
    rcases s.coverGood a b dis z with hz|hz
    · exact chart s.left (s.op b) (fun l p h =>
        ⟨fun e => e.elim id (s.lifts a b l p h),Or.inl⟩) (s.edgeIff a b) z hz
    exact chart s.right (s.flip.op a) (fun l p h =>
      ⟨fun e => e.elim (s.flip.lifts b a l p h) id,Or.inr⟩)
      (fun y h => by unfold B; rw [union_comm]; exact s.flip.edgeIff b a y h) z hz
  obtain ⟨S,e,h⟩ := t.build
  refine ⟨S,⟨s.left,b.cp.image a.emb.continuous,s.op b,?_,?_⟩,
    ⟨s.right,a.cp.image b.emb.continuous,s.flip.op a,?_,?_⟩,e⟩
  · intro y hy n U r p hp
    refine Iff.trans ?_ (h U (f ∘ r) p).symm
    refine ⟨fun cr => .inl ⟨r,hp.symm ▸ hy,cr,.rfl⟩,fun q => ?_⟩
    obtain ⟨l,_,cl,eq⟩ := q.elim id (s.lifts a b _ p ⟨_,hp.symm ▸ hy,rfl⟩)
    exact (DGlue.chartsCongr Y.smooth (eq.mono fun _ u => s.left.injective u)).mp cl
  · intro y hy
    change f y ∈ boundary S ↔ _
    rw [e]; exact s.edgeIff a b y hy
  · intro y hy n U r p hp
    refine Iff.trans ?_ (h U (g ∘ r) p).symm
    refine ⟨fun cr => .inr ⟨r,hp.symm ▸ hy,cr,.rfl⟩,fun q => ?_⟩
    obtain ⟨l,_,cl,eq⟩ := q.elim (s.flip.lifts b a _ p ⟨_,hp.symm ▸ hy,rfl⟩) id
    exact (DGlue.chartsCongr W.smooth (eq.mono fun _ u => s.right.injective u)).mp cl
  intro y hy
  change g y ∈ boundary S ↔ _
  rw [e]; unfold B; rw [union_comm]; exact s.flip.edgeIff b a y hy
end UnionSquare

variable {a : Wall k q → X.X}

namespace Local
variable {s : Attachment X Y a} (h : Local s K)
include h

lemma block {x : X.X} (hx : x ∉ K) : s.old x ∉ range s.block := by
  rintro ⟨p,e⟩
  obtain ⟨v,hv,_⟩ := (s.meet _ _).mp e.symm
  exact hx (h.sub ⟨v,hv⟩)

lemma away {x : X.X} (hx : x ∉ K) : s.old x ∉ range s.rounding.chart := by
  rintro ⟨⟨v,y⟩,e⟩
  let R := s.rounding
  let p := R.change.symm y
  have hy : R.chart (v,R.change p) = s.old x := by
    rw [show R.change p = y from R.change.apply_symm_apply _]; exact e
  by_cases t : 0 ≤ p.val.1
  · let z : Rim k q × leftHalf R.radius := (v,⟨p.val,p.property.1,t⟩)
    exact hx (h.left ⟨z,s.oldEmb.injective ((R.oldChart z).trans hy)⟩)
  let z : Rim k q × quadrant R.radius :=
    (v,⟨p.val,p.property.1,le_of_not_ge t,p.property.2.resolve_left t⟩)
  exact h.block hx ⟨_,(R.blockChart z).trans hy⟩

lemma fixed {x : X.X} (hx : x ∉ K) : s.old x ∉ s.rounding.zone :=
  fun ⟨p,_,e⟩ => h.away hx ⟨p,e⟩

variable (b : Clean X W j H) (dis : Disjoint K H)
  {f : Y.X → Z.X} {g : W.X → Z.X}
  (sq : UnionSquare s.old j f g)
  (cf : Clean Y Z f (s.old '' H)) (cg : Clean W Z g (j '' K))
include b dis sq cf cg

lemma transport [CompactSpace Y.X] [CompactSpace W.X] :
    ∃ t : Attachment W Z (j ∘ a), Local t (j '' K) ∧ t.old = g ∧ t.block = f ∘ s.block := by
  let := Z.smooth.topologicalManifold.hausdorff
  have miss (p) : s.block p ∉ s.old '' H := by
    rintro ⟨x,hx,e⟩
    exact h.block (disjoint_right.mp dis hx) ⟨p,e.symm⟩
  have ht : ∀ p, j (a p) ∉ j '' H := fun p u =>
    disjoint_left.mp dis (h.sub (mem_range_self p)) (b.emb.injective.mem_set_image.mp u)
  have bad : ∀ x ∈ K, x ∉ H := fun _ hx => disjoint_left.mp dis hx
  have meet (x p) : g x = f (s.block p) ↔ ∃ z, (j ∘ a) z = x ∧ wall z = p := by
    constructor
    · intro e
      obtain ⟨y,ey,rfl⟩ := sq.meet _ _ e.symm
      obtain ⟨z,rfl,rfl⟩ := (s.meet _ _).mp ey
      exact ⟨z,rfl,rfl⟩
    rintro ⟨z,rfl,rfl⟩
    exact (sq.eq _).symm.trans (congrArg f ((s.meet _ _).mpr ⟨z,rfl,rfl⟩))
  let P : Pushout W Z (j ∘ a) :=
    { old := g
      block := f ∘ s.block
      oldEmb := cg.emb
      blockEmb := cf.emb.comp s.blockEmb
      meet := meet
      quotientMap := by
        have c := cg.emb.continuous.sumElim (cf.emb.continuous.comp s.blockEmb.continuous)
        apply c.isClosedMap.isQuotientMap c
        intro z
        rcases sq.cover z with ⟨y,rfl⟩|⟨w,rfl⟩
        · obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
          · exact ⟨.inl _,(sq.eq x).symm⟩
          exact ⟨.inr p,rfl⟩
        exact ⟨.inl w,rfl⟩ }
  let R : Rounding P :=
    { radius := s.rounding.radius
      support := s.rounding.support
      pos := s.rounding.pos
      small := s.rounding.small
      graph := s.rounding.graph
      smooth := s.rounding.smooth
      domain := s.rounding.domain
      shape := s.rounding.shape
      change := s.rounding.change
      fixed := s.rounding.fixed
      chart := f ∘ s.rounding.chart
      product := cf.post s.rounding.product (by
        rintro p ⟨x,hx,e⟩
        exact h.away (disjoint_right.mp dis hx) ⟨_,e.symm⟩)
      left := j ∘ s.rounding.left
      right := s.rounding.right
      leftProduct := b.post s.rounding.leftProduct (fun p => bad _ (h.left (mem_range_self _)))
      rightProduct := s.rounding.rightProduct
      leftFace := fun p => (b.bd _ (bad _ (h.left (mem_range_self p)))).trans (s.rounding.leftFace p)
      rightWall := s.rounding.rightWall
      rightFree := s.rounding.rightFree
      center := s.rounding.center
      oldChart := fun p => (sq.eq _).symm.trans (congrArg f (s.rounding.oldChart p))
      blockChart := fun p => congrArg f (s.rounding.blockChart p) }
  have zone : R.zone = f '' s.rounding.zone := by
    unfold Rounding.zone
    rw [← image_comp]
  have band : ∀ z, P.old ((j ∘ a) z) ∉ R.zone → BandAt P (j '' K) z := by
    intro z hz
    obtain ⟨U,r,ou,zu,rp,us,m,l,n,hl,cm,cl,cn,e,t⟩ := h.band z (fun e =>
      hz (zone.symm ▸ (show g (j (a z)) ∈ f '' s.rounding.zone from ⟨_,e,sq.eq _⟩)))
    refine ⟨U,r,ou,zu,rp,us,f ∘ m,j ∘ l,n,fun p => ⟨_,hl p,rfl⟩,cf.post cm ?_,
      b.post cl (fun p => bad _ (hl p)),cn,fun p hp =>
        ⟨congrArg j (e p hp).1,(e p hp).2⟩,fun p u hu =>
        ⟨(congrArg f (t p u hu).1).trans (sq.eq _),fun v hv =>
          congrArg f ((t p u hu).2 v hv)⟩⟩
    rintro ⟨w,v⟩
    by_cases hv : 0 ≤ v.val
    · let p : U × Ico (0 : ℝ) r := (w,⟨v.val,hv,v.property.2⟩)
      rw [show m (w,v) = s.old (l p) from (t p v rfl).1]
      exact fun y => bad _ (hl p) (s.oldEmb.injective.mem_set_image.mp y)
    let p : U × Ico (0 : ℝ) r := (w,⟨-v.val,by linarith,by linarith [v.property.1]⟩)
    let u : Ioo (-r) r := ⟨-v.val,by linarith,by linarith [v.property.1]⟩
    rw [show m (w,v) = s.block (n p) from (t p u rfl).2 v (neg_neg _).symm]
    exact miss _
  have foot : framed W (j ∘ a) := by
    refine ⟨s.foot.1,?_,b.emb.comp s.foot.2.2.1,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (b.bd _ (bad _ (h.sub (mem_range_self z)))).mpr (s.foot.2.1 (mem_range_self z))
    intro z m U l p hp
    exact (s.foot.2.2.2 z m U l p hp).trans
      (b.sm _ (bad _ (h.sub (mem_range_self z))) m U (a ∘ l) p (congrArg a hp))
  refine ⟨{ toPushout := P, foot := foot, rounding := R, original := ?_, added := ?_,
            glue := ?_ },⟨cg,?_,?_,band⟩,rfl,rfl⟩
  · intro w hw ha
    by_cases hk : w ∈ j '' K
    · obtain ⟨x,hx,rfl⟩ := hk
      have hs := s.original x (fun u => hw (zone.symm ▸
        (show g (j x) ∈ f '' s.rounding.zone from ⟨_,u,sq.eq _⟩)))
        (by rintro ⟨y,rfl⟩; exact ha (mem_range_self y))
      have hf := cf.sm (s.old x) (fun u => bad _ hx (s.oldEmb.injective.mem_set_image.mp u))
      intro m U l p hp
      by_cases c : ContinuousAt l p
      · have ex (t : U) : ∃ y, l t ∈ j '' Hᶜ → j y = l t := by
          by_cases u : l t ∈ j '' Hᶜ
          · obtain ⟨y,_,e⟩ := u; exact ⟨y,fun _ => e⟩
          exact ⟨x,fun e => (u e).elim⟩
        choose r hr using ex
        have e : j ∘ r =ᶠ[𝓝 p] l := (c.eventually (b.op.eventually_mem
          (show l p ∈ j '' Hᶜ from ⟨x,bad _ hx,hp.symm⟩))).mono hr
        have er : r p = x := b.emb.injective (e.eq_of_nhds.trans hp)
        have ee : f ∘ s.old ∘ r =ᶠ[𝓝 p] g ∘ l := e.mono fun t u =>
          (sq.eq _).trans (congrArg g u)
        exact (DGlue.chartsCongr W.smooth e).symm.trans
          ((b.sm _ (bad _ hx) m U r p er).symm.trans ((hs m U r p er).trans
            ((hf m U (s.old ∘ r) p (congrArg s.old er)).trans (DGlue.chartsCongr Z.smooth ee))))
      exact iff_of_false (fun t => c t.1) (fun t => c (cg.emb.isInducing.continuousAt_iff.mpr t.1))
    exact cg.sm w hk
  · intro p hp hw m U l x hx
    rw [zone] at hp
    exact (s.added p (fun e => hp ⟨_,e,rfl⟩) hw m U l x hx).trans
      (cf.sm _ (miss p) m U (s.block ∘ l) x (congrArg s.block hx))
  · intro z hz
    obtain ⟨U,r,o,u,t,v,m,l,n,_,cm,cl,cn,e,p⟩ := band z hz
    exact ⟨U,r,o,u,t,v,m,l,n,cm,cl,cn,e,p⟩
  · rintro _ ⟨z,rfl⟩; exact ⟨_,h.sub (mem_range_self z),rfl⟩
  rintro _ ⟨z,rfl⟩; exact ⟨_,h.left (mem_range_self z),rfl⟩

end Local


/-- Form the topological union by attaching the same block to W, then
use the two unchanged open pieces to specify its smooth structure. -/
theorem build {s : Attachment X Y a} [CompactSpace X.X] [CompactSpace Y.X] [CompactSpace W.X]
    (h : Local s K) (b : Clean X W j H) (dis : Disjoint K H) :
    ∃ (Z : Body.{u} (d+1)) (f : Y.X → Z.X) (g : W.X → Z.X),
      CompactSpace Z.X ∧ UnionSquare s.old j f g ∧ Clean Y Z f (s.old '' H) ∧
      Clean W Z g (j '' K) ∧
      boundary Z.smooth = Edge Y f (s.old '' H) ∪ Edge W g (j '' K) := by
  have := W.smooth.topologicalManifold.hausdorff
  have := W.smooth.topologicalManifold.secondCountable
  obtain ⟨Q⟩ := joined (b.emb.comp s.foot.2.2.1)
  have := Q.sep
  have := Q.count
  let π := Sum.elim s.old s.block
  let v := Sum.elim (Q.old ∘ j) Q.block
  have cross (x p) : s.old x = s.block p ↔ Q.old (j x) = Q.block p := by
    rw [s.meet, Q.meet]
    simp only [Function.comp_apply, b.emb.injective.eq_iff]
  have fibers (x y) : π x = π y ↔ v x = v y := by
    rcases x with x|x <;> rcases y with y|y
    · exact s.oldEmb.injective.eq_iff.trans (Q.left.comp b.emb).injective.eq_iff.symm
    · exact cross x y
    · exact eq_comm.trans ((cross y x).trans eq_comm)
    exact s.blockEmb.injective.eq_iff.trans Q.right.injective.eq_iff.symm
  have sur : Function.Surjective π := s.quotientMap.surjective
  let m := v ∘ Function.surjInv sur
  have lift (x) : m (π x) = v x := (fibers _ _).mp (Function.rightInverse_surjInv sur _)
  have inj : Function.Injective m := by
    intro x y e
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    rw [lift,lift] at e
    exact (fibers x y).mpr e
  have cm : Continuous m := by
    apply s.quotientMap.continuous_iff.mpr
    rw [show m ∘ Sum.elim s.old s.block = v from funext lift]
    exact (Q.left.continuous.comp b.emb.continuous).sumElim Q.right.continuous
  have sq : UnionSquare s.old j m Q.old := by
    refine ⟨(cm.isClosedEmbedding inj).isEmbedding,Q.left,?_,fun x => lift (.inl x),?_⟩
    · intro z
      obtain ⟨w|p,rfl⟩ := Q.quotient.surjective z
      · exact Or.inr ⟨w,rfl⟩
      exact Or.inl ⟨s.block p,lift (.inr p)⟩
    intro y w e
    obtain ⟨x|p,rfl⟩ := sur y
    · exact ⟨x,rfl,Q.left.injective ((lift (.inl x)).symm.trans e)⟩
    obtain ⟨z,hz,rfl⟩ := (Q.meet w p).mp (e.symm.trans (lift (.inr p)))
    exact ⟨a z,(s.meet _ _).mpr ⟨z,rfl,rfl⟩,hz⟩
  obtain ⟨S,cf,cg,bd⟩ := sq.smooth h.ext b dis
  exact ⟨⟨Q.Z,.halfSpace,S⟩,m,Q.old,Q.compact,sq,cf,cg,bd⟩

end Patchwork
end JointTopology.Reorder.Sort
