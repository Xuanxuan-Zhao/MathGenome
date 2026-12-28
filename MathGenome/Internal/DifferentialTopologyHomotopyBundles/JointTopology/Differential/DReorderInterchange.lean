import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace JointTopology.Reorder
open HandleData SurgeryData AttachTransport QuadraticData TraceMorse Set Filter Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
section Swap
open Surgery
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {X : Type u} [TopologicalSpace X] {i j : ℕ}
    {a : Wall k q → X} {b : Wall i j → X}

/-- The reverse-order pushout has exactly the same target space and the same
two parametrized blocks. Its new old-summand inclusion is determined on both
pieces of the other single-handle quotient. -/
structure ReverseJoin (P : Joined a) (Q : Joined b) (R : Joined (P.old ∘ b)) where
  old : Q.Z → R.Z
  oldEmb : IsEmbedding old
  onBase : ∀ x, old (Q.old x) = R.old (P.old x)
  onBlock : ∀ y, old (Q.block y) = R.block y
  meet : ∀ x p, old x = R.old (P.block p) ↔ ∃ z, Q.old (a z) = x ∧ wall z = p
  quotient : IsQuotientMap (Sum.elim old (R.old ∘ P.block))

theorem embedJoin {Y : Type u} [TopologicalSpace Y] {l : X → Y} (hl : IsEmbedding l)
    (Q : Joined b) (R : Joined (l ∘ b)) :
    ∃ f : Q.Z → R.Z, IsEmbedding f ∧ (∀ x, f (Q.old x) = R.old (l x)) ∧
      ∀ y, f (Q.block y) = R.block y := by
  let u := Sum.elim Q.old Q.block
  let v := Sum.elim (R.old ∘ l) R.block
  have h (x y) : u x = u y ↔ v x = v y := by
    have mix (x : X) (y : Handle i j) :
        Q.old x = Q.block y ↔ R.old (l x) = R.block y := by
      rw [Q.meet,R.meet]
      simp only [Function.comp_apply,hl.injective.eq_iff]
    rcases x with x|x <;> rcases y with y|y
    · exact Q.left.injective.eq_iff.trans
        (R.left.injective.comp hl.injective).eq_iff.symm
    · exact mix x y
    · exact eq_comm.trans ((mix y x).trans eq_comm)
    · exact Q.right.injective.eq_iff.trans R.right.injective.eq_iff.symm
  have surj : Function.Surjective u := Q.quotient.surjective
  let f := v ∘ Function.surjInv surj
  have eq (x) : f (u x) = v x := (h _ _).mp (Function.rightInverse_surjInv surj _)
  have hf : Continuous f := by
    apply Q.quotient.continuous_iff.mpr
    rw [show f ∘ Sum.elim Q.old Q.block = v from funext eq]
    exact (R.left.continuous.comp hl.continuous).sumElim R.right.continuous
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    rw [eq,eq] at e
    exact (h x y).mpr e
  let : CompactSpace Q.Z := Q.compact
  let : T2Space R.Z := R.sep
  exact ⟨f,(hf.isClosedEmbedding inj).isEmbedding,fun x => eq (.inl x),fun y => eq (.inr y)⟩

theorem disjointBlocks (P : Joined a) (R : Joined (P.old ∘ b))
    (hd : Disjoint (range a) (range b)) :
    Disjoint (range (R.old ∘ P.block)) (range R.block) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  obtain ⟨w,hw,_⟩ := (R.meet _ _).mp h.symm
  obtain ⟨z,hz,_⟩ := (P.meet _ _).mp hw
  exact disjoint_left.mp hd ⟨z,hz⟩ (mem_range_self w)

theorem reverseJoin (P : Joined a) (Q : Joined b) (R : Joined (P.old ∘ b))
    (hd : Disjoint (range a) (range b)) : Nonempty (ReverseJoin P Q R) := by
  obtain ⟨f,hf,hx,hy⟩ := embedJoin P.left Q R
  refine ⟨⟨f,hf,hx,hy,?_,?_⟩⟩
  · intro x p
    constructor
    · intro h
      obtain ⟨x|y,rfl⟩ := Q.quotient.surjective x
      · change f (Q.old x) = _ at h
        rw [hx] at h
        obtain ⟨z,hz,hp⟩ := (P.meet _ _).mp (R.left.injective h)
        exact ⟨z,congrArg Q.old hz,hp⟩
      · change f (Q.block y) = _ at h
        rw [hy] at h
        exact (disjoint_left.mp (disjointBlocks P R hd) (mem_range_self p) ⟨y,h⟩).elim
    · rintro ⟨z,rfl,rfl⟩
      rw [hx]
      exact congrArg R.old ((P.meet _ _).mpr ⟨z,rfl,rfl⟩)
  · let : CompactSpace Q.Z := Q.compact
    let : T2Space R.Z := R.sep
    have hc := hf.continuous.sumElim (R.left.continuous.comp P.right.continuous)
    apply hc.isClosedMap.isQuotientMap hc
    intro z
    obtain ⟨x|y,rfl⟩ := R.quotient.surjective z
    · obtain ⟨x|p,rfl⟩ := P.quotient.surjective x
      · exact ⟨.inl (Q.old x),hx x⟩
      · exact ⟨.inr p,rfl⟩
    · exact ⟨.inl (Q.block y),hy y⟩
end Swap
section Assembly
open SmoothManifolds Surgery.TraceCharts.Prepared
variable {Z : Type u} [TopologicalSpace Z] {W Y : Body.{u} (d+1)}

/-- A smooth piece placed inside a common topological space. Only the
specified open part is used for the atlas. -/
structure Piece (W : Body.{u} (d+1)) (Z : Type u) [TopologicalSpace Z] where
  put : W.X → Z
  emb : IsEmbedding put
  use : Set W.X
  opened : IsOpen (put '' use)

namespace Piece
variable (P : Piece W Z) (Q : Piece Y Z)
def Plot : Plots Z := fun s f x =>
  ∃ g : s → W.X, g x ∈ P.use ∧ charts W.smooth s g x ∧ P.put ∘ g =ᶠ[𝓝 x] f

def Compatible : Prop :=
  ∀ {m : ℕ} {s : Set (ModelData.Euclidean m)} (g : s → W.X) (h : s → Y.X)
    (x : s), g x ∈ P.use → h x ∈ Q.use → P.put ∘ g =ᶠ[𝓝 x] Q.put ∘ h →
      (charts W.smooth s g x ↔ charts Y.smooth s h x)

def Marks (B : Set Z) : Prop :=
  ∀ y ∈ P.use, P.put y ∈ B ↔ y ∈ boundary W.smooth

def Agrees (S : Manifold (d+1) .halfSpace Z) : Prop :=
  ∀ p ∈ P.use, matchesAt (charts W.smooth) (charts S) P.put p

variable {P Q} {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s} {g h : s → Z}

theorem continuous (hg : P.Plot s g x) : ContinuousAt g x := by
  obtain ⟨w,_,hw,he⟩ := hg
  exact (P.emb.continuous.continuousAt.comp hw.1).congr he

theorem congr (hg : P.Plot s g x) (e : g =ᶠ[𝓝 x] h) : P.Plot s h x := by
  obtain ⟨w,hu,hw,he⟩ := hg
  exact ⟨w,hu,hw,he.trans e⟩

theorem plotEquiv (hc : P.Compatible Q) (w : s → W.X) (hw : w x ∈ P.use) :
    charts W.smooth s w x ↔ P.Plot s (P.put ∘ w) x ∨ Q.Plot s (P.put ∘ w) x := by
  refine ⟨fun hp => .inl ⟨w,hw,hp,.rfl⟩,?_⟩
  rintro (⟨v,_,hv,he⟩ | ⟨v,hu,hv,he⟩)
  · exact (DGlue.chartsCongr W.smooth (show v =ᶠ[𝓝 x] w from
      he.mono fun _ e => P.emb.injective e)).mp hv
  · exact (hc w v x hw hu he.symm).mpr hv

theorem marked {B : Set Z} (hb : P.Marks B) {R : Plots Z}
    (cont : ∀ {m} {s : Set (ModelData.Euclidean m)} {f : s → Z} {x : s},
      R s f x → ContinuousAt f x)
    (cg : ∀ {m} {s : Set (ModelData.Euclidean m)} {f h : s → Z} {x : s},
      R s f x → f =ᶠ[𝓝 x] h → R s h x)
    (hm : ∀ {m} {s : Set (ModelData.Euclidean m)} (w : s → W.X) {x : s}, w x ∈ P.use →
      (charts W.smooth s w x ↔ R s (P.put ∘ w) x))
    {z : W.X} (hz : z ∈ P.use) : MarkedAt (d+1) R B (P.put z) := by
  let : Nonempty W.X := ⟨z⟩
  have ho : IsOpen P.use := by
    simpa only [preimage_image_eq _ P.emb.injective] using P.opened.preimage P.emb.continuous
  have hop : IsOpenEmbedding (P.use.domRestrict P.put) :=
    ⟨P.emb.comp IsEmbedding.subtypeVal,by rw [range_domRestrict]; exact P.opened⟩
  let e : OpenPartialHomeomorph W.X Z := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (P.emb.injective.injOn.toPartialEquiv P.put P.use) P.emb.continuous.continuousOn hop.isOpenMap ho
  obtain ⟨c,hz',ht,hbc,_⟩ := DGlue.standard W.smooth z
  have hz0 : z ∈ e.source := hz
  refine ⟨e.symm.trans c,⟨e.map_source hz0,?_⟩,?_,?_⟩
  · change e.symm (e z) ∈ c.source
    rwa [e.left_inv hz0]
  · intro n u f t h
    have hs : f t ∈ e.target := h.1
    have hg : e.symm (f t) ∈ c.source := h.2
    have eq (hf : ContinuousAt f t) : f =ᶠ[𝓝 t] P.put ∘ e.symm ∘ f :=
      (hf.eventually (e.open_target.eventually_mem hs)).mono fun _ hy => (e.right_inv hy).symm
    have iff := hm (e.symm ∘ f) (x := t) (e.map_target hs)
    constructor
    · intro hr
      have hf := cont hr
      exact ⟨hf,((ht u _ t hg).mp (iff.mpr (cg hr (eq hf)))).2⟩
    · rintro ⟨hf,ha⟩
      exact cg (iff.mp ((ht u _ t hg).mpr ⟨(e.symm.continuousAt hs).comp hf,ha⟩)) (eq hf).symm
  · intro y hy
    have eq : P.put (e.symm y) = y := e.right_inv hy.1
    have hr := hb (e.symm y) (e.map_target hy.1)
    rw [eq] at hr
    exact hr.trans (hbc _ hy.2)

theorem assemble [T2Space Z] [SecondCountableTopology Z] {B : Set Z}
    (hc : P.Compatible Q) (hp : P.Marks B) (hq : Q.Marks B)
    (cover : ∀ z, z ∈ P.put '' P.use ∨ z ∈ Q.put '' Q.use) :
    ∃ S : Manifold (d+1) .halfSpace Z, boundary S = B ∧ P.Agrees S ∧ Q.Agrees S := by
  let R : Plots Z := fun s f x => P.Plot s f x ∨ Q.Plot s f x
  have cont {m} {s : Set (ModelData.Euclidean m)} {f : s → Z} {x : s}
      (h : R s f x) : ContinuousAt f x := h.elim continuous continuous
  have cg {m} {s : Set (ModelData.Euclidean m)} {f h : s → Z} {x : s}
      (a : R s f x) (e : f =ᶠ[𝓝 x] h) : R s h x :=
    a.imp (fun b => congr b e) (fun b => congr b e)
  have rev : Q.Compatible P := fun f g t hf hg eq => (hc g f t hg hf eq.symm).symm
  have right {m} {s : Set (ModelData.Euclidean m)} (w : s → Y.X) {x : s} (hw : w x ∈ Q.use) :
      charts Y.smooth s w x ↔ R s (Q.put ∘ w) x := (plotEquiv rev w hw).trans or_comm
  have cov : TestedCover (d+1) R B := by
    intro z
    rcases cover z with ⟨p,hp',rfl⟩|⟨q,hq',rfl⟩
    · exact marked hp cont cg (fun {_} {_} w {_} h => plotEquiv hc w h) hp'
    · exact marked hq cont cg right hq'
  obtain ⟨S,bd,plots⟩ := cov.build
  refine ⟨S,bd,?_,?_⟩
  · rintro _ hu n s f x rfl
    exact (plotEquiv hc f hu).trans (plots _ _ _).symm
  · rintro _ hu n s f x rfl
    exact (right f hu).trans (plots _ _ _).symm


/-- The two inclusions have a common parametrization over the overlap.
For handles the parameter space is the original body away from the two
closed neighborhoods in which the attachment charts may have changed. -/
theorem via {V : Body.{u} (d+1)} {l : V.X → W.X} {r : V.X → Y.X}
    (eq : ∀ v, P.put (l v) = Q.put (r v))
    (patch : ∀ p ∈ P.use, ∀ q ∈ Q.use, P.put p = Q.put q →
      ∃ v, l v = p ∧ r v = q ∧
        range (P.put ∘ l) ∈ 𝓝 (P.put p) ∧
        matchesAt (charts V.smooth) (charts W.smooth) l v ∧
        matchesAt (charts V.smooth) (charts Y.smooth) r v)
    (inj : Function.Injective l) : P.Compatible Q := by
  intro n s g h x hp hq he
  obtain ⟨v,hv,hw,op,hl,hr⟩ := patch _ hp _ hq he.self_of_nhds
  let : Nonempty V.X := ⟨v⟩
  let k := P.put ∘ l
  let w := Function.invFun k ∘ P.put ∘ g
  have hk : Function.Injective k := P.emb.injective.comp inj
  have wx : w x = v := by
    change Function.invFun k (P.put (g x)) = v
    rw [← hv]; exact Function.leftInverse_invFun hk v
  have aux (c : ContinuousAt (P.put ∘ g) x) :
      charts W.smooth s g x ↔ charts Y.smooth s h x := by
    have ek : k ∘ w =ᶠ[𝓝 x] P.put ∘ g := by
      filter_upwards [c.preimage_mem_nhds op] with y hy
      exact Function.invFun_eq hy
    have el : l ∘ w =ᶠ[𝓝 x] g := ek.mono fun _ hh => P.emb.injective hh
    have er : r ∘ w =ᶠ[𝓝 x] h :=
      (ek.trans he).mono fun y hh => Q.emb.injective ((eq (w y)).symm.trans hh)
    exact (DGlue.chartsCongr W.smooth el).symm.trans ((hl n s w x wx).symm.trans
      ((hr n s w x wx).trans (DGlue.chartsCongr Y.smooth er)))
  exact ⟨fun b => (aux (P.emb.continuous.continuousAt.comp b.1)).mp b,
    fun b => (aux ((Q.emb.continuous.continuousAt.comp b.1).congr he.symm)).mpr b⟩

end Piece
end Assembly

namespace ReverseJoin
open Surgery SmoothManifolds
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {X : Type u} [TopologicalSpace X] {i j : ℕ}
    {a : Wall k q → X} {b : Wall i j → X}
    {P : Joined a} {Q : Joined b} {R : Joined (P.old ∘ b)}

def reverse (S : ReverseJoin P Q R) : Joined (Q.old ∘ a) where
  Z := R.Z
  compact := R.compact
  sep := R.sep
  count := R.count
  old := S.old
  block := R.old ∘ P.block
  left := S.oldEmb
  right := R.left.comp P.right
  meet := S.meet
  quotient := S.quotient

def flip (S : ReverseJoin P Q R) : ReverseJoin Q P S.reverse where
  old := R.old
  oldEmb := R.left
  onBase := fun x => (S.onBase x).symm
  onBlock := fun _ => rfl
  meet := by
    intro x p
    change R.old x = S.old (Q.block p) ↔ _
    rw [S.onBlock]
    exact R.meet x p
  quotient := by
    change IsQuotientMap (Sum.elim R.old (S.old ∘ Q.block))
    rw [show S.old ∘ Q.block = R.block from funext S.onBlock]
    exact R.quotient

theorem outside (P : Joined a) {U : Set X} (hu : IsOpen U) (ha : Disjoint U (range a)) :
    IsOpen (P.old '' U) := by
  rw [← P.quotient.isCoinducing.isOpen_preimage]
  have eq : Sum.elim P.old P.block ⁻¹' (P.old '' U) = Sum.inl '' U := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      cases z with
      | inl y => exact ⟨x,hx,congrArg Sum.inl (P.left.injective he)⟩
      | inr p =>
        obtain ⟨v,hv,_⟩ := (P.meet x p).mp he
        exact (disjoint_left.mp ha hx ⟨v,hv⟩).elim
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [eq]
  exact isOpenMap_inl _ hu

def piece {c : ModelKind} (T : Manifold (d+1) c P.Z)
    (R : Joined (P.old ∘ b)) {B : Set X} (hb : IsCompact B) (ib : range b ⊆ B) :
    Piece (⟨P.Z,c,T⟩ : Body (d+1)) R.Z where
  put := R.old
  emb := R.left
  use := (P.old '' B)ᶜ
  opened := by
    let : T2Space P.Z := P.sep
    exact outside R (hb.image P.left.continuous).isClosed.isOpen_compl
      (disjoint_left.mpr (by rintro _ h ⟨p,rfl⟩; exact h ⟨b p,ib (mem_range_self p),rfl⟩))

theorem overlap (S : ReverseJoin P Q R) {A B : Set X} (ia : range a ⊆ A)
    {p : P.Z} {q' : Q.Z} (hp : p ∉ P.old '' B) (hq : q' ∉ Q.old '' A)
    (eq : R.old p = S.old q') :
    ∃ x, x ∉ A ∧ x ∉ B ∧ P.old x = p ∧ Q.old x = q' := by
  obtain ⟨x|y,rfl⟩ := P.quotient.surjective p
  · have e := S.oldEmb.injective ((S.onBase x).trans eq)
    exact ⟨x,fun hx => hq ⟨x,hx,e⟩,fun hx => hp ⟨x,hx,rfl⟩,rfl,e⟩
  · obtain ⟨v,hv,_⟩ := (S.meet q' y).mp eq.symm
    exact (hq ⟨a v,ia (mem_range_self _),hv⟩).elim

theorem cover (S : ReverseJoin P Q R) {A B : Set X}
    (_ia : range a ⊆ A) (ib : range b ⊆ B) (hd : Disjoint A B) (z : R.Z) :
    z ∈ R.old '' (P.old '' B)ᶜ ∨ z ∈ S.old '' (Q.old '' A)ᶜ := by
  obtain ⟨p|y,rfl⟩ := R.quotient.surjective z
  · by_cases h : p ∈ P.old '' B
    · obtain ⟨x,hx,rfl⟩ := h
      refine .inr ⟨Q.old x,?_,S.onBase x⟩
      rintro ⟨w,hw,he⟩
      exact disjoint_left.mp hd hw (Q.left.injective he ▸ hx : w ∈ B)
    exact .inl ⟨p,h,rfl⟩
  · refine .inr ⟨Q.block y,?_,S.onBlock y⟩
    rintro ⟨x,hx,he⟩
    obtain ⟨v,hv,_⟩ := (Q.meet x y).mp he
    exact disjoint_left.mp hd hx (ib ⟨v,hv⟩)

theorem commonOpen (P : Joined a) (R : Joined (P.old ∘ b))
     (cb : Continuous b) {x : X} (ha : x ∉ range a) (hb : x ∉ range b) :
    range (R.old ∘ P.old) ∈ 𝓝 (R.old (P.old x)) := by
  let : T2Space P.Z := P.sep
  have op : IsOpen (P.old '' (range a)ᶜ) := by
    have eq : P.old '' (range a)ᶜ = (range P.block)ᶜ := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩ ⟨p,hp⟩
        obtain ⟨v,hv,_⟩ := (P.meet w p).mp hp.symm
        exact hw ⟨v,hv⟩
      · intro h
        obtain ⟨w|p,rfl⟩ := P.quotient.surjective z
        · refine ⟨w,?_,rfl⟩
          rintro ⟨v,rfl⟩
          exact h ⟨wall v,((P.meet _ _).mpr ⟨v,rfl,rfl⟩).symm⟩
        exact (h ⟨p,rfl⟩).elim
    rw [eq]
    exact (isCompact_range P.right.continuous).isClosed.isOpen_compl
  have hbr : P.old x ∉ range (P.old ∘ b) := by
    rintro ⟨w,hw⟩
    exact hb ⟨w,P.left.injective hw⟩
  have op' := op.inter (isCompact_range (P.left.continuous.comp cb)).isClosed.isOpen_compl
  have op'' := outside R op' (disjoint_left.mpr fun _ h => h.2)
  refine mem_of_superset (op''.mem_nhds ⟨P.old x,⟨⟨x,ha,rfl⟩,hbr⟩,rfl⟩) ?_
  rintro _ ⟨_,⟨⟨y,_,rfl⟩,_⟩,rfl⟩
  exact mem_range_self y

/-- Assemble a single smooth body from two local modifications with disjoint
compact supports. Its boundary is the union of the surviving parts of the
two single-attachment boundaries. -/
theorem simultaneousAtlas (S : ReverseJoin P Q R) {c l r : ModelKind}
    (T : Manifold (d+1) c X) (U : Manifold (d+1) l P.Z) (V : Manifold (d+1) r Q.Z)
    {A B : Set X} (ca : IsCompact A) (cb : IsCompact B)
    (ia : range a ⊆ A) (ib : range b ⊆ B) (hd : Disjoint A B) (cont : Continuous b)
    (left : ∀ x ∉ A, matchesAt (charts T) (charts U) P.old x)
    (right : ∀ x ∉ B, matchesAt (charts T) (charts V) Q.old x)
    (bd : ∀ x ∉ A, x ∉ B → (P.old x ∈ boundary U ↔ Q.old x ∈ boundary V)) :
    ∃ Y : Manifold (d+1) .halfSpace R.Z,
      boundary Y = R.old '' (boundary U \ P.old '' B) ∪
        S.old '' (boundary V \ Q.old '' A) ∧
      (∀ p ∉ P.old '' B, matchesAt (charts U) (charts Y) R.old p) ∧
      (∀ q ∉ Q.old '' A, matchesAt (charts V) (charts Y) S.old q) := by
  let : T2Space R.Z := R.sep
  let : SecondCountableTopology R.Z := R.count
  let H := piece U R cb ib
  let K := piece V S.reverse ca ia
  let D := R.old '' (boundary U \ P.old '' B) ∪ S.old '' (boundary V \ Q.old '' A)
  have compat : H.Compatible K := by
    refine Piece.via (P := H) (Q := K) (V := ⟨X,c,T⟩) (l := P.old) (r := Q.old)
      (fun x => (S.onBase x).symm) ?_ P.left.injective
    intro p hp q hq eq
    obtain ⟨x,hx,hy,rfl,rfl⟩ := S.overlap ia hp hq eq
    exact ⟨x,rfl,rfl,commonOpen P R cont (fun h => hx (ia h)) (fun h => hy (ib h)),
      left x hx,right x hy⟩
  have h : H.Marks D := by
    intro p hp
    constructor
    · rintro (⟨p',⟨h,_⟩,e⟩ | ⟨q,⟨h,hq⟩,e⟩)
      · exact R.left.injective e ▸ h
      obtain ⟨x,hx,hy,rfl,rfl⟩ := S.overlap ia hp hq e.symm
      exact (bd x hx hy).mpr h
    · exact fun h => .inl ⟨p,⟨h,hp⟩,rfl⟩
  have k : K.Marks D := by
    intro q hq
    constructor
    · rintro (⟨p,⟨h,hp⟩,e⟩ | ⟨q',⟨h,_⟩,e⟩)
      · obtain ⟨x,hx,hy,rfl,rfl⟩ := S.overlap ia hp hq e
        exact (bd x hx hy).mp h
      exact S.oldEmb.injective e ▸ h
    · exact fun h => .inr ⟨q,⟨h,hq⟩,rfl⟩
  exact Piece.assemble compat h k (S.cover ia ib hd)
end ReverseJoin
section Insertion
open private openWithin from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
open Surgery.Remark
universe v
variable {n : ℕ} {X Y W Z : Body.{u} n} {a : Wall k q → X.X}
  {i : X.X → W.X} {j : Y.X → Z.X}

private theorem postOn {T : Type v} [TopologicalSpace T] {P : Plots T} {f : T → X.X}
    (h : openProduct P (charts X.smooth) f)
    (hi : IsEmbedding i) {U : Set X.X} (ho : IsOpen (i '' U))
    (hs : ∀ x ∈ U, matchesAt (charts X.smooth) (charts W.smooth) i x)
    (hf : ∀ t, f t ∈ U) :
    openProduct P (charts W.smooth) (i ∘ f) := by
  refine ⟨openWithin hi h.1 ho (by rintro _ ⟨t,rfl⟩; exact hf t),?_⟩
  intro z m s g x hx
  exact (h.2 z m s g x hx).trans (hs _ (hf _) m s (f ∘ g) x rfl)

/-- The part of the old body used in the local model embeds smoothly
in the new base. The corresponding region upstairs includes the block. -/
structure Insertion (s : Attachment X Y a) (t : Pushout W Z (i ∘ a))
    (j : Y.X → Z.X) where
  U : Set X.X
  opened : IsOpen U
  foot : range a ⊆ U
  rim : range s.rounding.left ⊆ U
  lower : IsEmbedding i
  lowerOpen : IsOpen (i '' U)
  lowerSmooth : ∀ x ∈ U, matchesAt (charts X.smooth) (charts W.smooth) i x
  lowerBoundary : ∀ x ∈ U, i x ∈ boundary W.smooth ↔ x ∈ boundary X.smooth
  V : Set Y.X
  old : ∀ x ∈ U, s.old x ∈ V
  block : range s.block ⊆ V
  upper : IsEmbedding j
  upperOpen : IsOpen (j '' V)
  upperSmooth : ∀ y ∈ V, matchesAt (charts Y.smooth) (charts Z.smooth) j y
  comm : ∀ x, t.old (i x) = j (s.old x)
  commBlock : ∀ p, t.block p = j (s.block p)
  exterior : ∀ w ∉ i '' U, matchesAt (charts W.smooth) (charts Z.smooth) t.old w

namespace Insertion
variable {s : Attachment X Y a} {t : Pushout W Z (i ∘ a)} (D : Insertion s t j)

theorem chartMem (p : Rim k q × s.rounding.domain) : s.rounding.chart p ∈ D.V := by
  let R := s.rounding
  let u := R.change.symm p.2
  have e : R.chart (p.1,R.change u) = R.chart p := by
    rw [show R.change u = p.2 from R.change.apply_symm_apply _]
  by_cases h : 0 ≤ u.val.1
  · let z : Rim k q × leftHalf R.radius := (p.1,⟨u.val,u.property.1,h⟩)
    exact (show s.old (R.left z) = R.chart p from (R.oldChart z).trans e) ▸
      D.old _ (D.rim (mem_range_self z))
  · let z : Rim k q × quadrant R.radius :=
      (p.1,⟨u.val,u.property.1,le_of_not_ge h,u.property.2.resolve_left h⟩)
    exact D.block ⟨_,(R.blockChart z).trans e⟩

def rounding : Rounding t where
  radius := s.rounding.radius
  support := s.rounding.support
  pos := s.rounding.pos
  small := s.rounding.small
  graph := s.rounding.graph
  smooth := s.rounding.smooth
  domain := s.rounding.domain
  shape := s.rounding.shape
  change := s.rounding.change
  fixed := s.rounding.fixed
  chart := j ∘ s.rounding.chart
  product := postOn (X := Y) (W := Z) s.rounding.product D.upper D.upperOpen D.upperSmooth D.chartMem
  left := i ∘ s.rounding.left
  right := s.rounding.right
  leftProduct := postOn (X := X) (W := W) s.rounding.leftProduct D.lower D.lowerOpen
    D.lowerSmooth (fun p => D.rim (mem_range_self p))
  rightProduct := s.rounding.rightProduct
  leftFace := fun p => (D.lowerBoundary _ (D.rim (mem_range_self p))).trans (s.rounding.leftFace p)
  rightWall := s.rounding.rightWall
  rightFree := s.rounding.rightFree
  center := s.rounding.center
  oldChart := fun p => (D.comm _).trans (congrArg j (s.rounding.oldChart p))
  blockChart := fun p => (D.commBlock _).trans (congrArg j (s.rounding.blockChart p))

theorem zone : D.rounding.zone = j '' s.rounding.zone := by
  rw [Rounding.zone,Rounding.zone,← image_comp]
  rfl

theorem oldTest {w : W.X} (hw : t.old w ∉ D.rounding.zone) (ha : w ∉ range (i ∘ a)) :
    matchesAt (charts W.smooth) (charts Z.smooth) t.old w := by
  by_cases hu : w ∈ i '' D.U
  · obtain ⟨v,hv,rfl⟩ := hu
    have hz : s.old v ∉ s.rounding.zone := by
      rw [D.zone,D.comm] at hw
      exact fun h => hw ⟨_,h,rfl⟩
    have hna : v ∉ range a := by rintro ⟨p,rfl⟩; exact ha ⟨p,rfl⟩
    intro m u f x hx
    let : Nonempty X.X := ⟨v⟩
    let g := Function.invFun i ∘ f
    have hg : g x = v := by
      rw [show g x = Function.invFun i (f x) from rfl,hx,Function.leftInverse_invFun D.lower.injective v]
    have eq (cf : ContinuousAt f x) : f =ᶠ[𝓝 x] i ∘ g := by
      filter_upwards [cf.preimage_mem_nhds (D.lowerOpen.mem_nhds
        (show f x ∈ i '' D.U from ⟨v,hv,hx.symm⟩))] with y hy
      obtain ⟨z,_,hz⟩ := hy
      exact (Function.invFun_eq (show f y ∈ range i from ⟨z,hz⟩)).symm
    have test (cf : ContinuousAt f x) :
        charts W.smooth u f x ↔ charts Z.smooth u (t.old ∘ f) x := by
      have et : (t.old ∘ f) =ᶠ[𝓝 x] j ∘ s.old ∘ g :=
        (eq cf).mono fun y h => (congrArg t.old h).trans (D.comm _)
      exact (DGlue.chartsCongr W.smooth (eq cf)).trans
        ((D.lowerSmooth _ hv m u g x hg).symm.trans ((s.original v hz hna m u g x hg).trans
          ((D.upperSmooth _ (D.old _ hv) m u (s.old ∘ g) x (congrArg s.old hg)).trans
            (DGlue.chartsCongr Z.smooth et.symm))))
    exact ⟨fun h => (test h.1).mp h,
      fun h => (test (t.oldEmb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  exact D.exterior w hu

/-- Restrict the old-side patch around the given wall point before
postcomposing it. Its negative half always lies in the block. -/
theorem signed (z : Wall k q) (hz : t.old ((i ∘ a) z) ∉ D.rounding.zone) :
    signedPatch t z := by
  have hn : s.old (a z) ∉ s.rounding.zone := by
    rw [Function.comp_apply,D.zone,D.comm] at hz
    exact fun h => hz ⟨_,h,rfl⟩
  obtain ⟨U,r,ho,hu,hr,hs,b,l,h,hb,hl,hh,h0,hg⟩ := s.glue z hn
  let p₀ : U × Ico (0:ℝ) r := (⟨z,hu⟩,⟨0,le_rfl,hr⟩)
  have hmem : p₀ ∈ l ⁻¹' D.U := by
    rw [mem_preimage,(h0 p₀ rfl).1]
    exact D.foot (mem_range_self _)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp
    (D.opened.preimage hl.1.continuous) p₀ hmem
  let T := U ∩ Metric.ball z ε
  have ht : IsOpen T := ho.inter Metric.isOpen_ball
  let δ := min ε r
  have hd := lt_min hε hr
  have dr : δ ≤ r := min_le_right _ _
  let g : T → U := Set.inclusion inter_subset_left
  have ig : IsOpenEmbedding g := IsOpenEmbedding.inclusion _ (ht.preimage continuous_subtype_val)
  let m : Ico (0:ℝ) δ → Ico (0:ℝ) r := Set.inclusion (Ico_subset_Ico_right dr)
  let n : Ioo (-δ) δ → Ioo (-r) r := Set.inclusion (Ioo_subset_Ioo (neg_le_neg dr) dr)
  have im : IsOpenEmbedding m := by
    apply IsOpenEmbedding.inclusion
    have eq : (Subtype.val : Ico (0:ℝ) r → ℝ) ⁻¹' Ico 0 δ =
        Subtype.val ⁻¹' Iio δ := by
      ext w
      exact ⟨fun h => h.2,fun h => ⟨w.property.1,h⟩⟩
    rw [eq]
    exact isOpen_Iio.preimage continuous_subtype_val
  have in' : IsOpenEmbedding n :=
    IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  let half := Prod.map g m
  let both := Prod.map g n
  have small (p : T × Ico (0:ℝ) δ) : l (half p) ∈ D.U := by
    apply he
    rw [Metric.mem_ball,Prod.dist_eq]
    refine max_lt p.1.property.2 ?_
    change dist p.2.val (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_left _ _)
  have small' (p : Band T δ) : b (both p) ∈ D.V := by
    rcases le_total 0 p.2.val with hp|hp
    · let t' : T × Ico (0:ℝ) δ := (p.1,⟨p.2.val,hp,p.2.property.2⟩)
      have eq : b (both p) = s.old (l (half t')) := (hg (half t') (n p.2) rfl).1
      rw [eq]
      exact D.old _ (small t')
    · let t' : T × Ico (0:ℝ) δ :=
        (p.1,⟨-p.2.val,neg_nonneg.mpr hp,neg_lt.mp p.2.property.1⟩)
      let w : Ioo (-r) r := ⟨-p.2.val,by
        constructor <;> linarith [p.2.property.1,p.2.property.2]⟩
      exact D.block ⟨_,((hg (half t') w rfl).2 (n p.2) (neg_neg _).symm).symm⟩
  refine ⟨T,δ,ht,⟨hu,Metric.mem_ball_self hε⟩,hd,inter_subset_left.trans hs,
    j ∘ b ∘ both,i ∘ l ∘ half,h ∘ half,?_,?_,?_,?_,?_⟩
  · exact postOn (X := Y) (W := Z)
      ⟨hb.1.comp (ig.prodMap in'),fun _ m u f x _ => hb.2 _ m u (both ∘ f) x rfl⟩
      D.upper D.upperOpen D.upperSmooth small'
  · exact postOn (X := X) (W := W)
      ⟨hl.1.comp (ig.prodMap im),fun _ m u f x _ => hl.2 _ m u (half ∘ f) x rfl⟩
      D.lower D.lowerOpen D.lowerSmooth small
  · exact ⟨hh.1.comp (ig.prodMap im),fun _ m u f x _ => hh.2 _ m u (half ∘ f) x rfl⟩
  · intro p hp
    exact ⟨congrArg i (h0 (half p) hp).1,(h0 (half p) hp).2⟩
  · intro p u hp
    obtain ⟨e₁,e₂⟩ := hg (half p) (n u) hp
    exact ⟨(congrArg j e₁).trans (D.comm _).symm,
      fun v hv => (congrArg j (e₂ (n v) hv)).trans (D.commBlock _).symm⟩

def attachment : Attachment W Z (i ∘ a) where
  toPushout := t
  rounding := D.rounding
  foot := by
    refine ⟨s.foot.1,?_,D.lower.comp s.foot.2.2.1,?_⟩
    · rintro _ ⟨p,rfl⟩
      exact (D.lowerBoundary _ (D.foot (mem_range_self p))).mpr (s.foot.2.1 (mem_range_self p))
    · intro z m u g x hx
      exact (s.foot.2.2.2 z m u g x hx).trans
        (D.lowerSmooth _ (D.foot (mem_range_self _)) m u (a ∘ g) x rfl)
  original := fun _ hw ha => D.oldTest hw ha
  added := by
    intro p hp h m u g x hx
    rw [D.zone,D.commBlock] at hp
    have hn : s.block p ∉ s.rounding.zone := fun h => hp ⟨_,h,rfl⟩
    rw [show t.block = j ∘ s.block from funext D.commBlock]
    exact (s.added p hn h m u g x hx).trans
      (D.upperSmooth _ (D.block (mem_range_self _)) m u (s.block ∘ g) x rfl)
  glue := D.signed
end Insertion
end Insertion
section Double
open Surgery SmoothManifolds
variable {W X Y : Body.{u} (d+1)} {i j : ℕ} {a : Wall k q → W.X} {b : Wall i j → W.X}

def asJoined (s : Attachment W X a) (h : CompactSpace X.X) : Joined a where
  Z := X.X
  compact := h
  sep := X.smooth.topologicalManifold.hausdorff
  count := X.smooth.topologicalManifold.secondCountable
  old := s.old
  block := s.block
  left := s.oldEmb
  right := s.blockEmb
  meet := s.meet
  quotient := s.quotientMap

/-- The support includes the entire old half of the rim chart. -/
structure Supported (s : Attachment W X a) (A : Set W.X) : Prop where
  compact : IsCompact A
  foot : range a ⊆ A
  rim : range s.rounding.left ⊆ A
  boundary_eq : ∀ x ∉ A, s.old x ∈ boundary X.smooth ↔ x ∈ boundary W.smooth

variable {s : Attachment W X a} {t : Attachment W Y b} {A B : Set W.X}

theorem Supported.unchanged (hs : Supported s A) (x : W.X) (hx : x ∉ A) :
    matchesAt (charts W.smooth) (charts X.smooth) s.old x := by
  refine s.original _ ?_ (fun h => hx (hs.foot h))
  rintro ⟨⟨v,y⟩,_,he⟩
  let R := s.rounding
  let p := R.change.symm y
  have hy : R.chart (v,R.change p) = s.old x := by
    rw [show R.change p = y from R.change.apply_symm_apply _]; exact he
  by_cases h : 0 ≤ p.val.1
  · let z : Rim k q × leftHalf R.radius := (v,⟨p.val,p.property.1,h⟩)
    exact hx (hs.rim ⟨z,s.oldEmb.injective ((R.oldChart z).trans hy)⟩)
  · let z : Rim k q × quadrant R.radius :=
      (v,⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩)
    obtain ⟨w,hw,_⟩ := (s.meet _ _).mp ((R.blockChart z).trans hy).symm
    exact hx (hs.foot ⟨w,hw⟩)

def asPushout (R : Joined (s.old ∘ b)) (T : Manifold (d+1) .halfSpace R.Z) :
    Pushout X (⟨R.Z,.halfSpace,T⟩ : Body (d+1)) (s.old ∘ b) :=
  ⟨R.old,R.block,R.left,R.right,R.meet,R.quotient⟩

def secondInsertion (hs : Supported s A) (ht : Supported t B) (hd : Disjoint A B)
    {cx : CompactSpace X.X} {cy : CompactSpace Y.X}
    {R : Joined (s.old ∘ b)} (S : ReverseJoin (asJoined s cx) (asJoined t cy) R)
    (T : Manifold (d+1) .halfSpace R.Z)
    (hu : ∀ p ∉ s.old '' B, matchesAt (charts X.smooth) (charts T) R.old p)
    (hv : ∀ q ∉ t.old '' A, matchesAt (charts Y.smooth) (charts T) S.old q) :
    Insertion (i := s.old) t (asPushout (s := s) R T) S.old where
  U := Aᶜ
  opened := by
    let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
    exact hs.compact.isClosed.isOpen_compl
  foot := fun _ h h' => disjoint_left.mp hd h' (ht.foot h)
  rim := fun _ h h' => disjoint_left.mp hd h' (ht.rim h)
  lower := s.oldEmb
  lowerOpen := by
    let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
    exact ReverseJoin.outside (asJoined s cx) hs.compact.isClosed.isOpen_compl
      (disjoint_left.mpr fun _ h h' => h (hs.foot h'))
  lowerSmooth := hs.unchanged
  lowerBoundary := hs.boundary_eq
  V := (t.old '' A)ᶜ
  old := by
    rintro x h ⟨y,hy,e⟩
    exact h (t.oldEmb.injective e ▸ hy)
  block := by
    rintro _ ⟨p,rfl⟩ ⟨x,hx,e⟩
    obtain ⟨v,hv,_⟩ := (t.meet _ _).mp e
    exact disjoint_left.mp hd hx (ht.foot ⟨v,hv⟩)
  upper := S.oldEmb
  upperOpen := (ReverseJoin.piece (P := asJoined t cy) Y.smooth S.reverse hs.compact hs.foot).opened
  upperSmooth := hv
  comm := fun x => (S.onBase x).symm
  commBlock := fun p => (S.onBlock p).symm
  exterior := by
    intro w hw
    apply hu
    rintro ⟨x,hx,rfl⟩
    exact hw ⟨x,fun h => disjoint_left.mp hd h hx,rfl⟩

/-- The simultaneous rounded body. Both orders use the very same maps
of the old body and blocks, and each rounding misses the other block. -/
structure DoubleAttachment (s : Attachment W X a) (t : Attachment W Y b)
    (A B : Set W.X) where
  Z : Body.{u} (d+1)
  compact : CompactSpace Z.X
  afterLeft : Attachment X Z (s.old ∘ b)
  afterRight : Attachment Y Z (t.old ∘ a)
  base : afterLeft.old ∘ s.old = afterRight.old ∘ t.old
  first : afterLeft.old ∘ s.block = afterRight.block
  second : afterRight.old ∘ t.block = afterLeft.block
  leftZone : afterLeft.rounding.zone = afterRight.old '' t.rounding.zone
  rightZone : afterRight.rounding.zone = afterLeft.old '' s.rounding.zone
  leftSmooth : ∀ p ∉ s.old '' B, matchesAt (charts X.smooth) (charts Z.smooth) afterLeft.old p
  rightSmooth : ∀ q ∉ t.old '' A, matchesAt (charts Y.smooth) (charts Z.smooth) afterRight.old q
  bd : boundary Z.smooth = afterLeft.old '' (boundary X.smooth \ s.old '' B) ∪
        afterRight.old '' (boundary Y.smooth \ t.old '' A)

theorem roundedInterchange (cx : CompactSpace X.X) (cy : CompactSpace Y.X)
    (hs : Supported s A) (ht : Supported t B) (hd : Disjoint A B) :
    Nonempty (DoubleAttachment s t A B) := by
  let P := asJoined s cx
  let Q := asJoined t cy
  let : T2Space X.X := X.smooth.topologicalManifold.hausdorff
  let : SecondCountableTopology X.X := X.smooth.topologicalManifold.secondCountable
  let : CompactSpace X.X := cx
  obtain ⟨R⟩ := Surgery.joined (s.oldEmb.comp t.foot.2.2.1)
  obtain ⟨S⟩ := reverseJoin P Q R (hd.mono hs.foot ht.foot)
  obtain ⟨T,bd,hu,hv⟩ := S.simultaneousAtlas W.smooth X.smooth Y.smooth hs.compact ht.compact
    hs.foot ht.foot hd t.foot.2.2.1.continuous hs.unchanged ht.unchanged
    (fun x hx hy => (hs.boundary_eq x hx).trans (ht.boundary_eq x hy).symm)
  let D := secondInsertion hs ht hd S T hu hv
  let E := secondInsertion ht hs hd.symm S.flip T hv hu
  exact ⟨⟨⟨R.Z,.halfSpace,T⟩,R.compact,D.attachment,E.attachment,
    funext fun x => (S.onBase x).symm,rfl,funext S.onBlock,D.zone,E.zone,hu,hv,bd⟩⟩

end Double
section Implant
open Surgery SmoothManifolds
variable {X Y W : Body.{u} (d+1)} {a : Wall k q → X.X}
  {i : X.X → W.X} {s : Attachment X Y a} {A U : Set X.X}

/-- Insert a local model for an attachment along a closed collar.
A is the compact support and U the (relatively) open collar without
its inner edge. The chart on the complement of the support is unchanged. -/
theorem implant (cx : CompactSpace X.X) (cy : CompactSpace Y.X) (cw : CompactSpace W.X)
    (hs : Supported s A) (hi : IsEmbedding i) (hu : IsOpen U)
    (ho : IsOpen (i '' U)) (sub : A ⊆ U)
    (sm : ∀ x ∈ U, matchesAt (charts X.smooth) (charts W.smooth) i x)
    (bd : ∀ x ∈ U, i x ∈ boundary W.smooth ↔ x ∈ boundary X.smooth) :
    ∃ (Z : Body.{u} (d+1)) (_ : CompactSpace Z.X)
      (t : Attachment W Z (i ∘ a)) (j : Y.X → Z.X),
      Supported t (i '' A) ∧ IsEmbedding j ∧
      (∀ x, j (s.old x) = t.old (i x)) ∧ (∀ p, j (s.block p) = t.block p) ∧
      (∀ y ∉ s.old '' Uᶜ, matchesAt (charts Y.smooth) (charts Z.smooth) j y) ∧
      boundary Z.smooth = t.old '' (boundary W.smooth \ i '' A) ∪
        j '' (boundary Y.smooth \ s.old '' Uᶜ) := by
  let : CompactSpace W.X := cw
  let : CompactSpace X.X := cx
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : SecondCountableTopology W.X := W.smooth.topologicalManifold.secondCountable
  obtain ⟨R⟩ := Surgery.joined (hi.comp s.foot.2.2.1)
  let : T2Space R.Z := R.sep
  let : SecondCountableTopology R.Z := R.count
  obtain ⟨j,hj,eq,eb⟩ := embedJoin hi (asJoined s cy) R
  change ∀ x, j (s.old x) = R.old (i x) at eq
  change ∀ p, j (s.block p) = R.block p at eb
  let V := (s.old '' Uᶜ)ᶜ
  have vm (x) (hx : x ∈ U) : s.old x ∈ V := by
    rintro ⟨y,hy,he⟩
    exact hy (s.oldEmb.injective he ▸ hx)
  have bm : range s.block ⊆ V := by
    rintro _ ⟨p,rfl⟩ ⟨x,hx,he⟩
    obtain ⟨w,hw,_⟩ := (s.meet _ _).mp he
    exact hx (sub (hs.foot ⟨w,hw⟩))
  have vo : IsOpen (j '' V) := by
    have ev : j '' V = (R.old '' (i '' U)ᶜ)ᶜ := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩ ⟨w,hw,he⟩
        apply hw
        obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
        · exact ⟨x,Classical.byContradiction fun hn => hy ⟨x,hn,rfl⟩,R.left.injective ((eq x).symm.trans he.symm)⟩
        obtain ⟨v,hv,_⟩ := (R.meet _ _).mp (he.trans (eb p))
        exact ⟨a v,sub (hs.foot (mem_range_self _)),hv⟩
      · intro hz
        obtain ⟨w|p,rfl⟩ := R.quotient.surjective z
        · have hw : w ∈ i '' U := Classical.byContradiction fun hn => hz ⟨w,hn,rfl⟩
          obtain ⟨x,hx,rfl⟩ := hw
          exact ⟨_,vm x hx,eq x⟩
        exact ⟨_,bm (mem_range_self p),eb p⟩
    rw [ev]
    exact (ho.isClosed_compl.isCompact.image R.left.continuous).isClosed.isOpen_compl
  have ia : range (i ∘ a) ⊆ i '' A := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,hs.foot (mem_range_self _),rfl⟩
  have ic := hs.compact.image hi.continuous
  let H : Piece W R.Z := ⟨R.old,R.left,(i '' A)ᶜ,ReverseJoin.outside R
    ic.isClosed.isOpen_compl (disjoint_left.mpr fun _ h h' => h (ia h'))⟩
  let K : Piece Y R.Z := ⟨j,hj,V,vo⟩
  have overlap (p : W.X) (hp : p ∈ H.use) (y : Y.X) (hy : y ∈ K.use)
      (e : R.old p = j y) : ∃ x ∈ U, x ∉ A ∧ i x = p ∧ s.old x = y := by
    obtain ⟨x|v,rfl⟩ := s.quotientMap.surjective y
    · have ex := R.left.injective ((eq x).symm.trans e.symm)
      exact ⟨x,Classical.byContradiction fun hn => hy ⟨x,hn,rfl⟩,fun h => hp ⟨x,h,ex⟩,ex,rfl⟩
    obtain ⟨w,hw,_⟩ := (R.meet _ _).mp (e.trans (eb v))
    exact (hp (ia ⟨w,hw⟩)).elim
  have compat : H.Compatible K := by
    refine Piece.via (P := H) (Q := K) (V := X) (l := i) (r := s.old)
      (fun x => (eq x).symm) ?_ hi.injective
    intro p hp y hy e
    obtain ⟨x,hx,hn,rfl,rfl⟩ := overlap p hp y hy e
    refine ⟨x,rfl,rfl,?_,sm x hx,hs.unchanged x hn⟩
    have op := ReverseJoin.outside R (ho.inter ic.isClosed.isOpen_compl)
      (disjoint_left.mpr fun _ h h' => h.2 (ia h'))
    refine mem_of_superset (op.mem_nhds ⟨i x,⟨⟨x,hx,rfl⟩,hp⟩,rfl⟩) ?_
    rintro _ ⟨_,⟨⟨w,_,rfl⟩,_⟩,rfl⟩
    exact mem_range_self w
  let B := R.old '' (boundary W.smooth \ i '' A) ∪ j '' (boundary Y.smooth \ s.old '' Uᶜ)
  have lh : H.Marks B := by
    intro p hp
    constructor
    · rintro (⟨p',⟨h,_⟩,e⟩ | ⟨y,⟨h,hy⟩,e⟩)
      · exact R.left.injective e ▸ h
      obtain ⟨x,hx,hn,rfl,rfl⟩ := overlap p hp y hy e.symm
      exact (bd x hx).mpr ((hs.boundary_eq x hn).mp h)
    · exact fun h => .inl ⟨p,⟨h,hp⟩,rfl⟩
  have rh : K.Marks B := by
    intro y hy
    constructor
    · rintro (⟨p,⟨h,hp⟩,e⟩ | ⟨y',⟨h,_⟩,e⟩)
      · obtain ⟨x,hx,hn,rfl,rfl⟩ := overlap p hp y hy e
        exact (hs.boundary_eq x hn).mpr ((bd x hx).mp h)
      exact hj.injective e ▸ h
    · exact fun h => .inr ⟨y,⟨h,hy⟩,rfl⟩
  have cov : ∀ z, z ∈ H.put '' H.use ∨ z ∈ K.put '' K.use := by
    intro z
    obtain ⟨w|v,rfl⟩ := R.quotient.surjective z
    · by_cases hw : w ∈ i '' A
      · obtain ⟨x,hx,rfl⟩ := hw
        exact .inr ⟨_,vm x (sub hx),eq x⟩
      exact .inl ⟨w,hw,rfl⟩
    exact .inr ⟨_,bm (mem_range_self _),eb v⟩
  obtain ⟨T,hT,h₁,h₂⟩ := Piece.assemble compat lh rh cov
  let Z : Body (d+1) := ⟨R.Z,.halfSpace,T⟩
  let t : Pushout W Z (i ∘ a) := ⟨R.old,R.block,R.left,R.right,R.meet,R.quotient⟩
  let D : Insertion (i := i) s t j :=
    ⟨U,hu,hs.foot.trans sub,hs.rim.trans sub,hi,ho,sm,bd,V,vm,bm,hj,vo,h₂,
      fun x => (eq x).symm,fun p => (eb p).symm,fun w hw => h₁ w
        (fun h => hw (image_mono sub h))⟩
  refine ⟨Z,R.compact,D.attachment,j,⟨ic,ia,?_,?_⟩,hj,eq,eb,h₂,hT⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,hs.rim (mem_range_self p),rfl⟩
  · intro x hx
    change R.old x ∈ boundary T ↔ _
    rw [hT]
    exact lh x hx
end Implant
section SmallTrace
open Surgery TraceCharts C3_1
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {a : Framing L k q} {P : Joined (topFoot a)}

private def restrictCorner (C : Corner P) (r : ℝ) (hr : 0 < r) (h : r < C.r) : Corner P := by
  have hs : angle r ⊆ angle C.r := fun p hp =>
    ⟨⟨hp.1.1.trans h,hp.1.2.trans h⟩,hp.2⟩
  have ho : IsOpenEmbedding (Set.inclusion hs) := by
    apply IsOpenEmbedding.inclusion
    have e : (Subtype.val : angle C.r → HandleData.Plane) ⁻¹' angle r = Subtype.val ⁻¹' square r := by
      ext x
      exact ⟨fun w => w.1,fun w => ⟨w,x.property.2⟩⟩
    rw [e]
    exact ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_subtype_val
  refine ⟨C.R,r,C.large,hr,h.trans C.small,(add_lt_add_right h 1).trans C.bound,C.b,
    C.full,C.agrees,C.opens,C.sides,C.j ∘ Prod.map id (Set.inclusion hs),
    C.patch.comp (IsOpenEmbedding.id.prodMap ho),?_,?_⟩
  · intro x
    exact C.old (x.1,⟨x.2.val,⟨x.2.property.1.1.trans h,x.2.property.1.2.trans h⟩,x.2.property.2⟩)
  · intro y
    exact C.block (y.1,⟨y.2.val,⟨y.2.property.1.1.trans h,y.2.property.1.2.trans h⟩,y.2.property.2⟩)

private theorem smallPrepared (P : Joined (topFoot a)) {U : Set L.X}
    (ho : IsOpen U) (ha : range a.a ⊆ U) :
    ∃ D : Prepared P, ∀ p : Rim k q × leftHalf D.r,
      (left (L := L) D.small D.bound D.b p).1 ∈ U := by
  obtain ⟨C⟩ := TraceCharts.corner P
  have hk := (ho.isClosed_compl.preimage C.full.1.continuous).isCompact
  have aux : ∃ r ∈ Ioo (0:ℝ) C.r, ∀ p : RimData.Wide k q C.R, ‖p.2.val‖ < 1+r → C.b p ∈ U := by
    by_cases h : (C.b ⁻¹' Uᶜ).Nonempty
    · obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn h (f := fun p => ‖p.2.val‖)
        (by fun_prop)
      have hx' : 1 < ‖x.2.val‖ := lt_of_not_ge fun h' => hx (ha ((C.sides x).2.mpr h'))
      obtain ⟨r,hr,hr'⟩ := exists_between (lt_min C.pos (sub_pos.mpr hx'))
      refine ⟨r,⟨hr,(lt_min_iff.mp hr').1⟩,fun p hp => ?_⟩
      by_contra hn
      have hle : ‖x.2.val‖ ≤ ‖p.2.val‖ := hmin (show p ∈ C.b ⁻¹' Uᶜ from hn)
      linarith [(lt_min_iff.mp hr').2]
    obtain ⟨r,hr,hr'⟩ := exists_between C.pos
    exact ⟨r,⟨hr,hr'⟩,fun p _ => Classical.byContradiction fun hn => h ⟨p,hn⟩⟩
  obtain ⟨r,hr,hm⟩ := aux
  let D := restrictCorner C r hr.1 hr.2
  obtain ⟨s,hp,hs⟩ := exists_between D.pos
  obtain ⟨g,hg,hg',f,hf,hf'⟩ := seamRounding (half_pos hp) ((half_lt_self hp).trans hs)
  obtain ⟨b,hb,hb',hb''⟩ := bandPatch P D.small (insideOpen (s/2)) (insideSub (half_pos hp))
  refine ⟨⟨D,s,hp,hs,g,hg,hg',f,hf,hf',b,hb,hb',hb''⟩,fun p =>
    hm (stripPoint D.small D.bound p) ?_⟩
  erw [leftNorm D.small D.bound p]
  have hh : -r < p.2.val.2 := (abs_lt.mp p.2.property.1.2).1
  linarith

def nearTop (L : Closed.{u} d) : Set (L.X × unitInterval) := {p | p.2 ≠ 0}

theorem smallAttachment (a : Framing L k q) (W : ProductCylinder L)
    {U : Set L.X} (ho : IsOpen U) (ha : range a.a ⊆ U) :
    ∃ (P : Joined (topFoot a)) (D : Prepared P) (E : D.Atlas) (A : Set (L.X × unitInterval)),
      Supported (E.attach W) A ∧ A ⊆ nearTop L ∧ ∀ x ∈ A, x.1 ∈ U := by
  obtain ⟨P⟩ := Surgery.topologicalTrace a
  let : CompactSpace L.X := L.closed.1
  have hK : IsCompact (range a.a) := isCompact_range a.emb.continuous
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  obtain ⟨V,hV,hav,hv⟩ := exists_compact_between hK ho ha
  obtain ⟨D',hD'⟩ := smallPrepared P isOpen_interior hav
  obtain ⟨E'⟩ := Prepared.atlas D'
  let A : Set (L.X × unitInterval) := {p | p.1 ∈ V ∧ 1-D'.r ≤ p.2.val}
  have hA : IsCompact A := ((hV.isClosed.preimage continuous_fst).inter
    (isClosed_le continuous_const continuous_snd.subtype_val)).isCompact
  have ht : range (topFoot a) ⊆ A := by
    rintro _ ⟨z,rfl⟩
    exact ⟨interior_subset (hav (mem_range_self _)),sub_le_self _ D'.pos.le⟩
  refine ⟨P,D',E',A,⟨hA,ht,?_,?_⟩,?_,fun _ h => hv h.1⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨interior_subset (hD' p),sub_le_sub_left (abs_lt.mp p.2.property.1.1).2.le _⟩
  · intro x hx
    change L.X × unitInterval at x
    change P.old x ∈ boundary E'.S ↔ x ∈ boundary W.S
    erw [E'.boundary_eq,W.bd,mem_union,TraceCharts.oldEnd P x]
    have hb : P.old x ∈ range P.bottom ↔ x ∈ range (Time.slice 0) := by
      exact ⟨fun ⟨u,h⟩ => ⟨u,P.left.injective h⟩,fun ⟨u,h⟩ => ⟨u,congrArg P.old h⟩⟩
    rw [hb,mem_union]
    refine or_congr Iff.rfl ⟨fun h => ⟨x.1,Prod.ext rfl h.1.symm⟩,?_⟩
    rintro ⟨z,rfl⟩
    refine ⟨rfl,?_⟩
    rintro ⟨w,_,hw⟩
    exact hx (ht ⟨w,Prod.ext hw rfl⟩)
  · intro p hp he
    have h : 1-D'.r ≤ p.2.val := hp.2
    rw [show p.2 = 0 from he] at h
    change 1-D'.r ≤ 0 at h
    linarith [D'.small]

variable {A : Closed.{u} d} {C : Cobordism A L}

/-- Use the same collar embedding for both attachments. -/
structure CollarModel (C : Cobordism A L) where
  W : ProductCylinder L
  i : L.X × unitInterval → C.W.X
  emb : IsEmbedding i
  openTop : IsOpen (i '' nearTop L)
  sm : ∀ x ∈ nearTop L, matchesAt (charts W.S) (charts C.W.smooth) i x
  top : ∀ x, i (x,1) = C.outgoing.map x
  bd : ∀ x ∈ nearTop L, i x ∈ boundary C.W.smooth ↔ x ∈ boundary W.S
  away : Disjoint (range C.incoming.map) (range i)

theorem collarModel (D : Collared C) : Nonempty (CollarModel C) := by
  obtain ⟨W⟩ := productCylinder L
  obtain ⟨r,hr,hs⟩ := exists_between D.right.pos
  let τ : unitInterval → Ico (0:ℝ) D.right.width := fun t =>
    ⟨r*(1-t.val),mul_nonneg hr.le (sub_nonneg.mpr t.property.2),
      (mul_le_of_le_one_right hr.le (sub_le_self _ t.property.1)).trans_lt hs⟩
  let m : L.X × unitInterval → L.X × Ico (0:ℝ) D.right.width := Prod.map id τ
  have ein : Function.Injective τ := by
    intro t u h
    exact Subtype.ext (sub_right_injective (mul_left_cancel₀ hr.ne'
      (show r*(1-t.val) = r*(1-u.val) from congrArg Subtype.val h)))
  let : CompactSpace L.X := L.closed.1
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have cm : Continuous m := by unfold m τ; fun_prop
  have em : IsEmbedding m := (cm.isClosedEmbedding (Function.injective_id.prodMap ein)).isEmbedding
  let i := D.right.j ∘ m
  have top (x) : i (x,1) = C.outgoing.map x := by
    have h : τ 1 = ⟨0,le_rfl,D.right.pos⟩ := Subtype.ext (by simp [τ])
    change D.right.j (x,τ 1) = _
    rw [h,D.right.base]
  have bd (x) : i x ∈ boundary C.W.smooth ↔ x.2 = 1 := by
    rw [show i x = D.right.j (m x) from rfl,D.right.inward]
    change r * (1-x.2.val) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right hr.ne',sub_eq_zero]
    exact ⟨fun h => Subtype.ext h.symm,fun h => by rw [h]; rfl⟩
  refine ⟨⟨W,i,D.right.product.1.isEmbedding.comp em,?_,?_,top,?_,?_⟩⟩
  · have eq : m '' nearTop L = {z | z.2.val < r} := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        have ht : 0 < p.2.val := lt_of_le_of_ne p.2.property.1
          (fun h => hp (Subtype.ext h.symm))
        exact mul_lt_of_lt_one_right hr (sub_lt_self _ ht)
      · intro hz
        change z.2.val < r at hz
        let t : unitInterval := ⟨1-z.2.val/r,
          sub_nonneg.mpr (div_le_one_of_le₀ hz.le hr.le),
          sub_le_self _ (div_nonneg z.2.property.1 hr.le)⟩
        refine ⟨(z.1,t),?_,Prod.ext rfl (Subtype.ext ?_)⟩
        · intro h
          have he : 1-z.2.val/r = 0 := congrArg Subtype.val (show t = 0 from h)
          exact (sub_pos.mpr ((div_lt_one hr).mpr hz)).ne' he
        · change r*(1-(1-z.2.val/r)) = z.2.val
          rw [sub_sub_cancel,mul_div_cancel₀ _ hr.ne']
    rw [show i = D.right.j ∘ m from rfl,image_comp,eq]
    exact D.right.product.1.isOpenMap _ (isOpen_lt continuous_snd.subtype_val continuous_const)
  · intro z _ n u f x hx
    refine (W.product u f x).symm.trans (Iff.trans ?_ (D.right.product.2 _ n u (m ∘ f) x rfl))
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨V,ho,hx,G,hG,eg⟩
      refine ⟨V,ho,hx,fun y => r*(1-G y),contDiffOn_const.mul (contDiffOn_const.sub hG),?_⟩
      filter_upwards [eg] with y hy
      rw [hy]; rfl
    · rintro ⟨V,ho,hx,G,hG,eg⟩
      refine ⟨V,ho,hx,fun y => 1-G y/r,contDiffOn_const.sub (hG.div_const r),?_⟩
      filter_upwards [eg] with y hy
      rw [hy]
      change 1-r*(1-(f y).2.val)/r = (f y).2.val
      rw [mul_div_cancel_left₀ _ hr.ne',sub_sub_cancel]
  · intro x hx
    rw [bd,W.bd]
    constructor
    · exact fun h => .inr ⟨x.1,Prod.ext rfl h.symm⟩
    · rintro (⟨z,h⟩|⟨z,h⟩)
      · exact (hx (congrArg Prod.snd h.symm)).elim
      exact congrArg Prod.snd h.symm
  · apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨p,hp⟩
    have hm : i p ∈ boundary C.W.smooth := hp.symm ▸ (C.incoming.incl x).property
    have he : C.outgoing.map p.1 = C.incoming.map x :=
      (top p.1).symm.trans ((congrArg i (show (p.1,1) = p from Prod.ext rfl ((bd p).mp hm).symm)).trans hp)
    exact disjoint_left.mp C.separate (mem_range_self x) ⟨p.1,Subtype.ext he⟩
end SmallTrace
section LocalPair
open Surgery TraceCharts C3_1
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {A : Closed.{u} d} {C : Cobordism A L} {i j : ℕ}

structure LocalAttachment (H : CollarModel C) (a : Framing L k q) where
  P : Joined (topFoot a)
  D : Prepared P
  E : D.Atlas
  V : Set (L.X × unitInterval)
  sub : V ⊆ nearTop L
  Z : Body.{u} (d+1)
  compact : CompactSpace Z.X
  t : Attachment C.W Z (C.outgoing.map ∘ a.a)
  upper : P.Z → Z.X
  support : Supported t (H.i '' V)
  emb : IsEmbedding upper
  old : ∀ x, upper (P.old x) = t.old (H.i x)
  block : ∀ p, upper (P.block p) = t.block p
  sm : ∀ y ∉ P.old '' (nearTop L)ᶜ, matchesAt (charts E.S) (charts Z.smooth) upper y
  bd : boundary Z.smooth = t.old '' (boundary C.W.smooth \ H.i '' V) ∪
        upper '' (boundary E.S \ P.old '' (nearTop L)ᶜ)

private theorem changeFoot {X Y : Body.{u} (d+1)} {f g : Wall k q → X.X}
    (t : Attachment X Y f) {V : Set X.X} (ht : Supported t V) (he : f = g) :
    ∃ s : Attachment X Y g, Supported s V ∧ t.old = s.old ∧ t.block = s.block := by
  subst g
  exact ⟨t,ht,rfl,rfl⟩

theorem localAttachment (H : CollarModel C) (a : Framing L k q)
    {U : Set L.X} (ho : IsOpen U) (ha : range a.a ⊆ U) :
    ∃ S : LocalAttachment H a, ∀ x ∈ S.V, x.1 ∈ U := by
  obtain ⟨P,D,E,V,hs,sub,hu⟩ := smallAttachment a H.W ho ha
  let : CompactSpace L.X := L.closed.1
  have op : IsOpen (nearTop L) := isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨Z,c,t,j,ht,hj,eq,eb,sm,bd⟩ := implant (W := C.W)
    (inferInstanceAs (CompactSpace (L.X × unitInterval))) P.compact C.compact hs H.emb op
    H.openTop sub H.sm H.bd
  have he : H.i ∘ topFoot a = C.outgoing.map ∘ a.a := funext fun x => H.top _
  obtain ⟨s,hs',eo,eb'⟩ := changeFoot t ht he
  rw [eo] at eq bd
  rw [eb'] at eb
  exact ⟨⟨P,D,E,V,sub,Z,c,s,j,hs',hj,eq,eb,sm,bd⟩,hu⟩

theorem localPair (D : Collared C) (a : Framing L k q) (b : Framing L i j)
    (h : Disjoint (range a.a) (range b.a)) :
    ∃ (H : CollarModel C) (S : LocalAttachment H a) (T : LocalAttachment H b),
      Disjoint (H.i '' S.V) (H.i '' T.V) ∧
      Nonempty (DoubleAttachment S.t T.t (H.i '' S.V) (H.i '' T.V)) := by
  let : CompactSpace L.X := L.closed.1
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  obtain ⟨U,V,ho,hv,ha,hb,hd⟩ := normal_separation
    (isCompact_range a.emb.continuous).isClosed (isCompact_range b.emb.continuous).isClosed h
  obtain ⟨H⟩ := collarModel D
  obtain ⟨S,hS⟩ := localAttachment H a ho ha
  obtain ⟨T,hT⟩ := localAttachment H b hv hb
  have dis : Disjoint (H.i '' S.V) (H.i '' T.V) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hd (hS x hx) (hT x (H.emb.injective he ▸ hy))
  exact ⟨H,S,T,dis,roundedInterchange S.compact T.compact S.support T.support dis⟩

theorem survivingFoot {X Y : Body.{u} (d+1)} {F : Face X L} {G : Face Y M}
    {a : Framing L k q} (s : Step F G a) (b : Framing L i j)
    (h : Disjoint (range a.a) (range b.a)) :
    ∃ b' : Framing M i j, G.map ∘ b'.a = s.glue.old ∘ F.map ∘ b.a := by
  let f : Wall i j → complement a := fun p => ⟨b.a p,by
    rintro ⟨z,_,he⟩
    exact disjoint_left.mp h ⟨z,he⟩ (mem_range_self p)⟩
  have ef : IsEmbedding f := .of_comp (b.emb.continuous.subtype_mk _) continuous_subtype_val b.emb
  refine ⟨⟨b.dim,s.endMap.keep ∘ f,s.endMap.kept.comp ef,?_⟩,funext fun p => s.oldEnd (f p)⟩
  intro z n U g x hx
  exact (b.smooth z n U g x hx).trans (s.endMap.keepSmooth _ n U (f ∘ g) x rfl)
end LocalPair
section LocalEnds
open Surgery TraceCharts C3_1 SmoothManifolds
variable {A : Closed.{u} d} {C : Cobordism A L} {H : CollarModel C} {a : Framing L k q}

private lemma faceEmbedding {Z : Body.{u} (d+1)} (F : Face Z L) : IsEmbedding F.map := by
  have := L.closed.1
  have : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  have h := faceParam F
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

private lemma faceComposition {Z Y : Body.{u} (d+1)} (F : Face Z L) {g : Z.X → Y.X}
    (eg : IsEmbedding g)
    (hg : ∀ z, matchesAt (charts Z.smooth) (charts Y.smooth) g (F.map z))
    (hb : range (g ∘ F.map) ⊆ boundary Y.smooth) :
    Param L.smooth Y.smooth (g ∘ F.map) := by
  obtain ⟨B,hB,_⟩ := DCollar.full Y
  let i : L.X → boundary Y.smooth := fun z => ⟨g (F.map z),hb (mem_range_self _)⟩
  have hi : IsEmbedding i := by
    have e := eg.comp (faceEmbedding F)
    exact .of_comp (e.continuous.subtype_mk _) continuous_subtype_val e
  have hm (z) : matchesAt (charts L.smooth) (charts B) i z := by
    intro n s f x hx
    subst z
    exact (Prepared.paramPlots (faceParam F) (faceEmbedding F) f x).trans
      ((hg _ n s (F.map ∘ f) x rfl).trans
        (Prepared.paramPlots (boundaryParam (W := Y) hB) IsEmbedding.subtypeVal (i ∘ f) x).symm)
  exact (paramEmb (DGlue.embeddingOfMatches hi (DGlue.smoothOfMatches hi.continuous hm) hm)).comp
    (boundaryParam (W := Y) hB)

namespace LocalAttachment
variable (S : LocalAttachment H a)

lemma incomingAway (x) : C.incoming.map x ∉ H.i '' S.V := by
  rintro ⟨p,_,h⟩
  exact disjoint_left.mp H.away (mem_range_self x) ⟨p,h⟩

lemma outgoingOnly : boundary S.E.S \ S.P.old '' (nearTop L)ᶜ = S.P.outgoing := by
  have e : S.P.old '' (nearTop L)ᶜ = range S.P.bottom := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,congrArg S.P.old (show (p.1,0) = p from Prod.ext rfl
        (not_not.mp (show ¬ p.2 ≠ 0 from hp)).symm)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,0),fun h => h rfl,rfl⟩
  rw [e,S.E.boundary_eq]
  exact Set.ext fun x => ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h,disjoint_left.mp S.P.distinct.symm h⟩⟩

lemma fullBoundary : boundary S.Z.smooth =
    range (S.t.old ∘ C.incoming.map) ∪ S.upper '' S.P.outgoing := by
  rw [S.bd,S.outgoingOnly]
  apply le_antisymm
  · refine union_subset ?_ subset_union_right
    rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
    have h : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases h with ⟨y,hy⟩|⟨y,hy⟩
    · exact Or.inl ⟨y,congrArg S.t.old (congrArg Subtype.val hy)⟩
    · have he : C.outgoing.map y = x := congrArg Subtype.val hy
      have hc : y ∈ complement a := by
        rintro ⟨p,_,hp⟩
        exact hu (S.support.foot ⟨p,(congrArg C.outgoing.map hp).trans he⟩)
      refine Or.inr ⟨S.P.old (y,1),Or.inl ⟨⟨y,hc⟩,rfl⟩,?_⟩
      rw [S.old,H.top,he]
  · refine union_subset ?_ subset_union_right
    rintro _ ⟨x,rfl⟩
    exact Or.inl ⟨_,⟨(C.incoming.incl x).property,S.incomingAway x⟩,rfl⟩

lemma separate (x) : S.t.old (C.incoming.map x) ∉ S.upper '' S.P.outgoing := by
  have hn (y) (e : C.outgoing.map y = C.incoming.map x) : False :=
    disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext e⟩
  rintro _h
  rcases _h with ⟨_,⟨p,rfl⟩|⟨p,rfl⟩,he⟩
  · change S.upper (S.P.old (p.val,1)) = _ at he
    rw [S.old,H.top] at he
    exact hn _ (S.t.oldEmb.injective he)
  · change S.upper (S.P.block (free p)) = _ at he
    rw [S.block] at he
    obtain ⟨z,hz,_⟩ := (S.t.meet _ _).mp he.symm
    exact hn _ hz

theorem marked : ∃ (M : Closed.{u} d) (F : Face S.Z A) (G : Face S.Z M)
    (s : Step C.outgoing G a), F.map = S.t.old ∘ C.incoming.map ∧
    s.glue = S.t ∧ Disjoint (range F.incl) (range G.incl) ∧
    range F.incl ∪ range G.incl = univ := by
  obtain ⟨E⟩ := S.E.ends
  have rg : range E.G.map = S.P.outgoing := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := E.e.surjective x
      rw [E.last]
      exact t.property
    exact fun h => ⟨E.e ⟨z,h⟩,E.last _⟩
  have eq : range (S.upper ∘ E.G.map) = S.upper '' S.P.outgoing := by
    erw [range_comp,rg]
  have hc := S.fullBoundary.trans (congrArg (range (S.t.old ∘ C.incoming.map) ∪ ·) eq.symm)
  have hi := faceComposition (Y := S.Z) C.incoming S.t.oldEmb
    (fun x => S.support.unchanged _ (S.incomingAway x)) (by rw [hc]; exact subset_union_left)
  have hg := faceComposition (Y := S.Z) (Z := S.E.body) E.G S.emb
    (fun x => S.sm _ (by
      have hx : E.G.map x ∈ S.P.outgoing := rg ▸ mem_range_self x
      rw [← S.outgoingOnly] at hx
      exact hx.2)) (by rw [hc]; exact subset_union_right)
  have hd : ∀ x y, (S.t.old ∘ C.incoming.map) x ≠ (S.upper ∘ E.G.map) y := by
    intro x y h
    apply S.separate x
    rw [← eq]
    exact ⟨y,h.symm⟩
  obtain ⟨F,G,hf,hg',hs,hb⟩ := makeEnds (A := A) (B := E.M) S.Z _ _ hi hg hd hc
  refine ⟨E.M,F,G,⟨S.t,E.replacement,?_,?_⟩,hf,rfl,hs,hb⟩
  · intro x
    rw [hg']
    change S.upper (E.G.map (E.e (S.P.keep x))) = _
    rw [E.last]
    exact (S.old (x.val,1)).trans (congrArg S.t.old (H.top x.val))
  · intro p
    rw [hg']
    change S.upper (E.G.map (E.e (S.P.insert p))) = _
    rw [E.last]
    exact S.block _
end LocalAttachment
end LocalEnds

open Surgery TraceCharts C3_1 SmoothManifolds
set_option maxHeartbeats 800000

section Ends
variable {A B : Closed.{u} d} {W Z : Body.{u} (d+1)}

private theorem endsRange (D : Cobordism A B) :
    boundary D.W.smooth = range D.incoming.map ∪ range D.outgoing.map := by
  ext x
  constructor
  · intro hx
    have h : (⟨x,hx⟩ : boundary D.W.smooth) ∈ range D.incoming.incl ∪ range D.outgoing.incl :=
      D.cover.symm ▸ mem_univ _
    rcases h with ⟨a,e⟩|⟨b,e⟩
    · exact Or.inl ⟨a,congrArg Subtype.val e⟩
    · exact Or.inr ⟨b,congrArg Subtype.val e⟩
  · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
    · exact (D.incoming.incl a).property
    · exact (D.outgoing.incl b).property

private theorem distinctEnds (D : Cobordism A B) (x y) :
    D.incoming.map x ≠ D.outgoing.map y := fun e =>
  disjoint_left.mp D.separate (mem_range_self x) ⟨y,Subtype.ext e.symm⟩

private theorem residual (Z : Body.{u} (d+1)) (_c : CompactSpace Z.X)
    {f : A.X → Z.X} (hf : Param A.smooth Z.smooth f)
    {V : Set Z.X} (cv : IsCompact V) (dv : Disjoint (range f) V)
    (hv : boundary Z.smooth = range f ∪ V) :
    ∃ (B : Closed.{u} d) (F : Face Z A) (G : Face Z B),
      F.map = f ∧ range G.map = V ∧ Disjoint (range F.incl) (range G.incl) ∧
        range F.incl ∪ range G.incl = univ := by
  obtain ⟨T,hT,_⟩ := DCollar.full Z
  let U : Set (boundary Z.smooth) := Subtype.val ⁻¹' V
  have := A.closed.1
  have := Z.smooth.topologicalManifold.hausdorff
  have hu : IsOpen U := by
    have eq : U = (Subtype.val ⁻¹' range f)ᶜ := by
      ext p
      have h : p.val ∈ range f ∪ V := hv ▸ p.property
      exact ⟨fun hp => disjoint_left.mp dv.symm hp,fun hp => h.resolve_left hp⟩
    rw [eq]
    have cf := continuous_iff_continuousAt.mpr fun x => (hf.sm x).1
    exact ((isCompact_range cf).isClosed.preimage continuous_subtype_val).isOpen_compl
  have cu : CompactSpace U := by
    apply isCompact_iff_compactSpace.mp
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' U = V from Set.ext fun x =>
      ⟨by rintro ⟨y,h,rfl⟩; exact h,fun h => ⟨⟨x,by rw [hv]; exact Or.inr h⟩,h,rfl⟩⟩]
    exact cv
  obtain ⟨R,_,hr,hi⟩ := exists_openSubset_smoothManifold T U hu
  have hm (z) : matchesAt (charts R) (charts T) Subtype.val z := by
    intro n s g x _
    refine ⟨DGlue.smoothPlots hi,fun h => ?_⟩
    obtain ⟨b,hb,hx⟩ := T.smoothStructure.property.1.1 (g x).val
    let v := b.subtypeRestr (s := ⟨U,hu⟩) ⟨g x⟩
    have hv' : v ∈ R.smoothStructure.val := by
      rw [hr]
      exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1
        U hu) ⟨⟨g x⟩,b,hb,rfl⟩
    exact (DGlue.testChart R hv' s g x (by simpa [v] using hx)).mpr
      ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1,h.2 b hb hx⟩
  let B : Closed.{u} d := ⟨⟨U,.euclidean,R⟩,cu,intrinsicBoundary_euclidean R⟩
  let g : B.X → Z.X := fun x => x.val.val
  have hg : range g = V := Set.ext fun x =>
    ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨⟨x,by rw [hv]; exact Or.inr h⟩,h⟩,rfl⟩⟩
  have hp := paramEmb (DGlue.embeddingOfMatches IsEmbedding.subtypeVal hi hm)
  obtain ⟨F,G,ef,eg,hs,hc⟩ := makeEnds (A := A) (B := B) Z f g hf
    (hp.comp (boundaryParam (W := Z) hT))
    (fun x y e => disjoint_left.mp dv (mem_range_self x) (e.symm ▸ y.property : f x ∈ V))
    (by rw [hg,hv])
  exact ⟨B,F,G,ef,eg ▸ hg,hs,hc⟩

private theorem oldFree {F : Face W L} {a : Framing L k q}
    (r : Attachment W Z (F.map ∘ a.a)) (x : L.X) (y : Wall q k) :
    r.old (F.map x) = r.block (free y) ↔ ∃ z : Rim k q,
      x = a.a (rim z) ∧ y = rim z.swap := by
  rw [r.meet]
  constructor
  · rintro ⟨w,h,e⟩
    have e₁ : w.1.val = y.2.val := congrArg (fun p : Handle k q => p.1.val) e
    have e₂ : w.2.val = y.1.val := congrArg (fun p : Handle k q => p.2.val) e
    exact ⟨(w.1,y.1),((faceEmbedding F).injective h).symm.trans
      (congrArg a.a (Prod.ext rfl (Subtype.ext e₂))),Prod.ext rfl (Subtype.ext e₁.symm)⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨rim z,rfl,rfl⟩

private theorem cutTest {F : Face W L} {G : Face Z M} {a : Framing L k q}
    (s : Step F G a) (x : L.X) :
    s.glue.old (F.map x) ∈ range G.map ↔ x ∈ complement a := by
  refine ⟨?_,fun h => ⟨_,s.oldEnd ⟨x,h⟩⟩⟩
  rintro ⟨y,e⟩
  obtain ⟨p|p,rfl⟩ := s.endMap.quotientMap.surjective y
  · change G.map (s.endMap.keep p) = _ at e
    rw [s.oldEnd] at e
    exact (faceEmbedding F).injective (s.glue.oldEmb.injective e) ▸ p.property
  · change G.map (s.endMap.insert p) = _ at e
    rw [s.newEnd] at e
    obtain ⟨z,rfl,_⟩ := (oldFree s.glue x p).mp e.symm
    rintro ⟨v,hv,eq⟩
    have h := a.emb.injective eq
    subst v
    exact (not_lt.mpr z.2.property.ge) hv
end Ends


section Transfer
variable {A B N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {a : Framing L k q} {b : Framing M k q}

private theorem smallSeam (R : Replacement a N) {U : Set N.X} (ho : IsOpen U)
    (hi : range R.insert ⊆ U) :
    ∃ w : ℝ, 0 < w ∧ ∃ l : Rim k q × Ioo (-w) w → Rim k q × Ioo (-R.width) R.width,
      IsOpenEmbedding l ∧ (∀ p, (l p).1 = p.1) ∧ (∀ p, (l p).2.val = p.2.val) ∧
      ∀ p, R.seam (l p) ∈ U := by
  let z : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have hs : (univ : Set (Rim k q)) ×ˢ {z} ⊆ R.seam ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    exact hi ⟨_,(R.center (x,z) rfl).symm⟩
  obtain ⟨A,V,_,hV,hA,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage R.product.1.continuous) hs
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
  have ht : (0 : ℝ) ∈ T := hz (mem_singleton z)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds ht)
  let w := min r R.width
  have sub : Ioo (-w) w ⊆ Ioo (-R.width) R.width := Ioo_subset_Ioo
    (neg_le_neg (min_le_right ..)) (min_le_right ..)
  let i := Set.inclusion sub
  have ei : IsOpenEmbedding i := by
    have em : IsEmbedding i := .of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
    refine ⟨em,?_⟩
    rw [show range i = Subtype.val ⁻¹' Ioo (-w) w from
      Set.ext fun x => ⟨by rintro ⟨p,rfl⟩; exact p.property,fun h => ⟨⟨x.val,h⟩,rfl⟩⟩]
    exact isOpen_Ioo.preimage continuous_subtype_val
  refine ⟨w,lt_min hr R.pos,Prod.map id i,IsOpenEmbedding.id.prodMap ei,fun _ => rfl,
    fun _ => rfl,fun p => h (a := (p.1,i p.2)) ⟨hA (mem_univ _),he ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_lt.mpr p.2.property).trans_le (min_le_left ..)

private theorem liftFace {X : Type*} [TopologicalSpace X] (G : Face Z B)
    {f : X → Z.X} (hf : IsEmbedding f) (h : range f ⊆ range G.map) :
    ∃ g : X → B.X, IsEmbedding g ∧ G.map ∘ g = f := by
  choose g e using fun x => h (mem_range_self (f := f) x)
  have eq : G.map ∘ g = f := funext e
  have eg := faceEmbedding G
  have e' : IsEmbedding (G.map ∘ g) := eq.symm ▸ hf
  exact ⟨g,.of_comp (eg.isInducing.continuous_iff.mpr e'.continuous) eg.continuous e',eq⟩

private theorem makeStep (F : Face W M) (G : Face Z B) (J : Face Y N)
    (r : Attachment W Z (F.map ∘ b.a)) (R : Replacement a N)
    {j : Y.X → Z.X} (ej : IsEmbedding j) {U : Set Y.X}
    (ou : IsOpen U) (oj : IsOpen (j '' U))
    (sm : ∀ y ∈ U, matchesAt (charts Y.smooth) (charts Z.smooth) j y)
    (agree : ∀ y ∈ U, j y ∈ range G.map ↔ y ∈ range J.map)
    (ins : ∀ p, J.map (R.insert p) ∈ U)
    (ei : ∀ p, j (J.map (R.insert p)) = r.block (free p))
    (rg : range G.map = range (fun x : complement b => r.old (F.map x.val)) ∪
      range (r.block ∘ free))
    (ks : ∀ x : complement b, matchesAt (fun s f t => charts M.smooth s (Subtype.val ∘ f) t)
      (charts Z.smooth) (fun x : complement b => r.old (F.map x.val)) x) :
    ∃ s : Step F G b, s.glue = r := by
  let K := fun x : complement b => r.old (F.map x.val)
  let I := j ∘ J.map ∘ R.insert
  have ie : I = r.block ∘ free := funext ei
  have cov : range G.map = range K ∪ range I := by rw [ie]; exact rg
  have eJ := faceEmbedding J
  have eG := faceEmbedding G
  obtain ⟨l,el,hl⟩ := liftFace G (f := K)
    (r.oldEmb.comp ((faceEmbedding F).comp IsEmbedding.subtypeVal)) (by rw [cov]; exact subset_union_left)
  obtain ⟨m,em,hm⟩ := liftFace G (f := I) (ej.comp (eJ.comp R.inserted))
    (by rw [cov]; exact subset_union_right)
  have meet (x y) : l x = m y ↔ ∃ z : Rim k q, x.val = b.a (rim z) ∧ y = rim z.swap := by
    rw [← eG.injective.eq_iff,show G.map (l x) = K x from congrFun hl x,show G.map (m y) = I y from congrFun hm y,ie]
    exact oldFree r _ _
  have := M.closed.1
  have := B.smooth.topologicalManifold.hausdorff
  have : CompactSpace (complement b) :=
    isCompact_iff_compactSpace.mp (open_foot b).isClosed_compl.isCompact
  have sur (x : B.X) : x ∈ range l ∪ range m := by
    have h := mem_range_self (f := G.map) x
    rw [cov,← hl,← hm,range_comp,range_comp] at h
    simpa only [mem_union,eG.injective.mem_set_image] using h
  have quot : IsQuotientMap (Sum.elim l m) := by
    have c := el.continuous.sumElim em.continuous
    apply c.isClosedMap.isQuotientMap c
    intro x
    rcases sur x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inl y,rfl⟩
    · exact ⟨.inr y,rfl⟩
  obtain ⟨w,hw,p,ep,hp,ht,hu⟩ := smallSeam R (ou.preimage eJ.continuous)
    (by rintro _ ⟨x,rfl⟩; exact ins x)
  let v := R.seam ∘ p
  have ev : IsOpenEmbedding v := R.product.1.comp ep
  have sub (x) : J.map (v x) ∈ U := hu x
  obtain ⟨z,ez,hz⟩ := liftFace G (ej.comp (eJ.comp ev.isEmbedding)) (by
    rintro _ ⟨x,rfl⟩
    exact (agree _ (sub x)).mpr (mem_range_self _))
  have oz : IsOpen (range z) := by
    obtain ⟨O,hO,eq⟩ := (ej.comp eJ).isInducing.isOpen_iff.mp ev.isOpen_range
    have eq' : range z = G.map ⁻¹' (O ∩ j '' U) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        rw [mem_preimage,show G.map (z t) = j (J.map (v t)) from congrFun hz t]
        exact ⟨show v t ∈ (j ∘ J.map) ⁻¹' O by rw [eq]; exact mem_range_self _,_,sub t,rfl⟩
      · rintro ⟨ho,y,hy,e⟩
        obtain ⟨t,rfl⟩ := (agree _ hy).mp ⟨x,e.symm⟩
        have h : t ∈ range v := by rw [← eq]; exact (e.symm ▸ ho : j (J.map t) ∈ O)
        obtain ⟨u,rfl⟩ := h
        exact ⟨u,eG.injective ((congrFun hz u).trans e)⟩
    rw [eq']
    exact (hO.inter oj).preimage eG.continuous
  have iz (x y) : z x = m y ↔ v x = R.insert y := by
    rw [← eG.injective.eq_iff,show G.map (z x) = j (J.map (v x)) from congrFun hz x,
      show G.map (m y) = j (J.map (R.insert y)) from congrFun hm y,
      ej.injective.eq_iff,eJ.injective.eq_iff]
  refine ⟨⟨r,⟨l,m,el,em,?_,?_,meet,quot,w,hw,z,⟨⟨ez,oz⟩,?_⟩,?_,?_⟩,
    fun x => congrFun hl x,fun y => congrFun (hm.trans ie) y⟩,rfl⟩
  · intro _ n s f x _
    have h := Prepared.paramPlots (faceParam G) eG (l ∘ f) x
    rw [← Function.comp_assoc,hl] at h
    exact (ks _ n s f x rfl).trans h.symm
  · intro _ n s f x _
    have h := Prepared.paramPlots (faceParam G) eG (m ∘ f) x
    rw [← Function.comp_assoc,hm] at h
    exact (R.insertSmooth _ n s f x rfl).trans
      ((Prepared.paramPlots (faceParam J) eJ (R.insert ∘ f) x).trans
        ((sm _ (ins _) n s (J.map ∘ R.insert ∘ f) x rfl).trans h.symm))
  · intro _ n s f x _
    have h := Prepared.paramPlots (faceParam G) eG (z ∘ f) x
    rw [← Function.comp_assoc,hz] at h
    refine Iff.trans ?_ ((R.product.2 _ n s (p ∘ f) x rfl).trans
      ((Prepared.paramPlots (faceParam J) eJ (v ∘ f) x).trans
        ((sm _ (sub _) n s (J.map ∘ v ∘ f) x rfl).trans h.symm)))
    simp only [ambient,Function.comp_def,hp,ht]
  · intro x hx
    apply (iz _ _).mpr
    rw [show v x = _ from R.center (p x) ((ht x).trans hx),hp]
  · intro x
    have h := R.sides (p x)
    rw [ht] at h
    have im : z x ∈ range m ↔ (p x).2.val ≤ 0 :=
      (show z x ∈ range m ↔ v x ∈ range R.insert from
        ⟨by rintro ⟨y,e⟩; exact ⟨y,((iz _ _).mp e.symm).symm⟩,
         by rintro ⟨y,e⟩; exact ⟨y,((iz _ _).mpr e.symm).symm⟩⟩).trans (R.sides _).2
    rw [ht] at im
    refine ⟨⟨?_,?_⟩,im⟩
    · rintro ⟨a',ha⟩
      by_contra! hn
      obtain ⟨y,hy⟩ := im.mpr hn.le
      obtain ⟨t,_,rfl⟩ := (meet _ _).mp (ha.trans hy.symm)
      apply hn.not_ge
      apply h.1.mp
      have hc : a.a (rim t) ∈ complement a := by
        rintro ⟨u,hu',e⟩
        have := a.emb.injective e
        subst u
        exact (not_lt.mpr t.2.property.ge) hu'
      exact ⟨_,((R.meet ⟨_,hc⟩ _).mpr ⟨t,rfl,rfl⟩).trans ((iz _ _).mp hy.symm).symm⟩
    · intro hx
      rcases sur (z x) with hl'|⟨y,hy⟩
      · exact hl'
      obtain ⟨a',ha⟩ := h.1.mpr hx
      obtain ⟨t,_,rfl⟩ := (R.meet a' y).mp (ha.trans ((iz _ _).mp hy.symm))
      have hc : b.a (rim t) ∈ complement b := by
        rintro ⟨u,hu',e⟩
        have := b.emb.injective e
        subst u
        exact (not_lt.mpr t.2.property.ge) hu'
      exact ⟨_,((meet ⟨_,hc⟩ _).mpr ⟨t,rfl,rfl⟩).trans hy⟩
end Transfer


section Square
variable {i j : ℕ} {A B N : Closed.{u} d} {C : Cobordism A L}
  {D : Cobordism A M} {E : Cobordism A N}
  {a : Framing L k q} {b : Framing L i j}
  {s : Step C.outgoing D.outgoing a} {t : Step C.outgoing E.outgoing b}
  {U V : Set C.W.X}

private theorem outsideEnd (hs : Supported s.glue U) {x : C.W.X} (hx : x ∉ U) :
    s.glue.old x ∈ range D.outgoing.map ↔ x ∈ range C.outgoing.map := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨p|p,rfl⟩ := s.endMap.quotientMap.surjective y
    · change D.outgoing.map (s.endMap.keep p) = _ at e
      rw [s.oldEnd] at e
      exact ⟨_,s.glue.oldEmb.injective e⟩
    · change D.outgoing.map (s.endMap.insert p) = _ at e
      rw [s.newEnd] at e
      obtain ⟨v,hv,_⟩ := (s.glue.meet _ _).mp e.symm
      exact (hx (hs.foot ⟨v,hv⟩)).elim
  · rintro ⟨y,rfl⟩
    apply (cutTest s y).mpr
    rintro ⟨p,_,e⟩
    exact hx (hs.foot ⟨p,congrArg C.outgoing.map e⟩)

private structure Square (s : Step C.outgoing D.outgoing a) (t : Step C.outgoing E.outgoing b)
    (U V : Set C.W.X) where
  hs : Supported s.glue U
  ht : Supported t.glue V
  hd : Disjoint U V
  ls : s.glue.old ∘ C.incoming.map = D.incoming.map
  rt : t.glue.old ∘ C.incoming.map = E.incoming.map
  away : ∀ x, C.incoming.map x ∉ U ∪ V
  R : DoubleAttachment s.glue t.glue U V

namespace Square
variable (P : Square (C := C) (D := D) (E := E) s t U V)

def flip : Square (C := C) (D := E) (E := D) t s V U :=
  ⟨P.ht,P.hs,P.hd.symm,P.rt,P.ls,by rw [union_comm]; exact P.away,
   ⟨P.R.Z,P.R.compact,P.R.afterRight,P.R.afterLeft,P.R.base.symm,P.R.second,P.R.first,
     P.R.rightZone,P.R.leftZone,P.R.rightSmooth,P.R.leftSmooth,P.R.bd.trans (union_comm ..)⟩⟩

def base := P.R.afterLeft.old ∘ s.glue.old
def patch := P.R.afterLeft.old '' (range D.outgoing.map \ s.glue.old '' V)
def total := P.patch ∪ P.flip.patch

lemma common (x) : P.R.afterLeft.old (s.glue.old x) = P.R.afterRight.old (t.glue.old x) :=
  congrFun P.R.base x

lemma patchAway (x) : P.base (C.incoming.map x) ∉ P.patch := by
  rintro ⟨y,⟨⟨z,hz⟩,_⟩,e⟩
  apply distinctEnds D x z
  rw [← P.ls]
  exact (P.R.afterLeft.oldEmb.injective e).symm.trans hz.symm

lemma allBoundary : boundary P.R.Z.smooth = range (P.base ∘ C.incoming.map) ∪ P.total := by
  have e : P.R.afterLeft.old ∘ D.incoming.map = P.base ∘ C.incoming.map := by rw [← P.ls]; rfl
  have e' : P.R.afterRight.old ∘ E.incoming.map = P.base ∘ C.incoming.map := by
    rw [← P.rt]; exact funext fun x => (P.common _).symm
  have sub : Disjoint (range D.incoming.map) (s.glue.old '' V) := by
    rw [← P.ls,range_comp]
    exact (disjoint_left.mpr (by rintro _ ⟨x,rfl⟩ h; exact P.away x (Or.inr h)) :
      Disjoint (range C.incoming.map) V).image s.glue.oldEmb.injective.injOn (subset_univ _) (subset_univ _)
  have sub' : Disjoint (range E.incoming.map) (t.glue.old '' U) := by
    rw [← P.rt,range_comp]
    exact (disjoint_left.mpr (by rintro _ ⟨x,rfl⟩ h; exact P.away x (Or.inl h)) :
      Disjoint (range C.incoming.map) U).image t.glue.oldEmb.injective.injOn (subset_univ _) (subset_univ _)
  rw [P.R.bd,endsRange D,endsRange E,union_sdiff_distrib,union_sdiff_distrib,
    sub.sdiff_eq_left,sub'.sdiff_eq_left,image_union,image_union,
    ← range_comp,← range_comp,e,e']
  exact (union_union_distrib_left ..).symm

lemma totalAway : Disjoint (range (P.base ∘ C.incoming.map)) P.total := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ (h|h)
  · exact P.patchAway x h
  · apply P.flip.patchAway x
    change P.R.afterRight.old (t.glue.old (C.incoming.map x)) ∈ P.flip.patch
    rw [← P.common]
    exact h

lemma agree (y) (hy : y ∉ t.glue.old '' U) :
    P.R.afterRight.old y ∈ P.total ↔ y ∈ range E.outgoing.map := by
  refine ⟨?_,fun h => Or.inr ⟨y,⟨h,hy⟩,rfl⟩⟩
  rintro (⟨z,⟨hz,hn⟩,he⟩|⟨z,⟨hz,_⟩,he⟩)
  · obtain ⟨x|p,rfl⟩ := s.glue.quotientMap.surjective z
    · change P.R.afterLeft.old (s.glue.old x) = _ at he
      rw [P.common] at he
      have eq := P.R.afterRight.oldEmb.injective he
      subst y
      have hx : x ∉ U := fun h => hy ⟨_,h,rfl⟩
      have hv : x ∉ V := fun h => hn ⟨_,h,rfl⟩
      exact (outsideEnd P.ht hv).mpr ((outsideEnd P.hs hx).mp hz)
    · have e : P.R.afterRight.old y = P.R.afterRight.block p :=
        he.symm.trans (congrFun P.R.first p)
      obtain ⟨w,hw,_⟩ := (P.R.afterRight.meet _ _).mp e
      exact (hy ⟨_,P.hs.foot (mem_range_self w),hw⟩).elim
  · exact P.R.afterRight.oldEmb.injective he ▸ hz

include P in
lemma safeInsert (p) : E.outgoing.map (t.endMap.insert p) ∉ t.glue.old '' U := by
  rw [t.newEnd]
  rintro ⟨x,hx,e⟩
  obtain ⟨w,hw,_⟩ := (t.glue.meet _ _).mp e
  exact disjoint_left.mp P.hd hx (P.ht.foot ⟨w,hw⟩)

variable {b' : Framing M i j}

private lemma cutEq (eb : D.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ b.a)
    {x y} (he : s.glue.old (C.outgoing.map x) = D.outgoing.map y) :
    x ∈ complement b ↔ y ∈ complement b' := by
  have h (p) : b.a p = x ↔ b'.a p = y := by
    rw [← (faceEmbedding D.outgoing).injective.eq_iff,
      show D.outgoing.map (b'.a p) = _ from congrFun eb p,← he]
    exact ((s.glue.oldEmb.injective.comp (faceEmbedding C.outgoing).injective).eq_iff).symm
  exact not_congr ⟨by rintro ⟨p,hp,e⟩; exact ⟨p,hp,(h p).mp e⟩,
    by rintro ⟨p,hp,e⟩; exact ⟨p,hp,(h p).mpr e⟩⟩

lemma totalRange (eb : D.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ b.a) :
    P.total = range (fun x : complement b' => P.R.afterLeft.old (D.outgoing.map x.val)) ∪
      range (P.R.afterLeft.block ∘ free) := by
  ext z
  constructor
  · rintro (⟨_,⟨⟨x,rfl⟩,hn⟩,rfl⟩|⟨_,⟨⟨y,rfl⟩,hn⟩,rfl⟩)
    · refine Or.inl ⟨⟨x,?_⟩,rfl⟩
      rintro ⟨p,_,e⟩
      exact hn ⟨_,P.ht.foot (mem_range_self p),(congrFun eb p).symm.trans
        (congrArg D.outgoing.map e)⟩
    · obtain ⟨p|p,rfl⟩ := t.endMap.quotientMap.surjective y
      · change E.outgoing.map (t.endMap.keep p) ∉ t.glue.old '' U at hn
        rw [t.oldEnd] at hn
        have hu : C.outgoing.map p.val ∉ U := fun h => hn ⟨_,h,rfl⟩
        obtain ⟨x,ex⟩ := (outsideEnd P.hs hu).mpr (mem_range_self _)
        refine Or.inl ⟨⟨x,(cutEq eb ex.symm).mp p.property⟩,?_⟩
        exact (congrArg P.R.afterLeft.old ex).trans ((P.common _).trans
          (congrArg P.R.afterRight.old (t.oldEnd p).symm))
      · exact Or.inr ⟨p,(congrFun P.R.second (free p)).symm.trans
          (congrArg P.R.afterRight.old (t.newEnd p).symm)⟩
  · rintro (⟨x,rfl⟩|⟨p,rfl⟩)
    · by_cases h : D.outgoing.map x.val ∈ s.glue.old '' V
      · obtain ⟨w,hw,e⟩ := h
        have hu := disjoint_left.mp P.hd.symm hw
        obtain ⟨y,rfl⟩ := (outsideEnd P.hs hu).mp ⟨_,e.symm⟩
        have hy := (cutEq eb e).mpr x.property
        refine Or.inr ⟨_,⟨(cutTest t _).mpr hy,?_⟩,(P.common _).symm.trans
          (congrArg P.R.afterLeft.old e)⟩
        exact fun h => hu (t.glue.oldEmb.injective.mem_set_image.mp h)
      exact Or.inl ⟨_,⟨mem_range_self _,h⟩,rfl⟩
    · exact Or.inr ⟨_,⟨mem_range_self _,P.safeInsert p⟩,
        (congrArg P.R.afterRight.old (t.newEnd p)).trans (congrFun P.R.second _)⟩


lemma keptSmooth (eb : D.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ b.a)
    (x : complement b') :
    matchesAt (fun s f t => charts M.smooth s (Subtype.val ∘ f) t)
      (charts P.R.Z.smooth) (fun x : complement b' => P.R.afterLeft.old (D.outgoing.map x.val)) x := by
  intro n S f z hx
  subst x
  let g := D.outgoing.map ∘ Subtype.val ∘ f
  have test := Prepared.paramPlots (faceParam D.outgoing) (faceEmbedding D.outgoing)
    (Subtype.val ∘ f) z
  refine test.trans ?_
  change charts D.W.smooth S g z ↔ charts P.R.Z.smooth S (P.R.afterLeft.old ∘ g) z
  by_cases h : g z ∈ s.glue.old '' V
  case neg => exact P.R.leftSmooth _ h n S g z rfl
  obtain ⟨w,hw,ew⟩ := h
  have hu := disjoint_left.mp P.hd.symm hw
  obtain ⟨y,rfl⟩ := (outsideEnd P.hs hu).mp ⟨_,ew.symm⟩
  by_cases cg : ContinuousAt g z
  case neg =>
    exact iff_of_false (fun h => cg h.1)
      (fun h => cg (P.R.afterLeft.oldEmb.isInducing.continuousAt_iff.mpr h.1))
  have := C.W.smooth.topologicalManifold.hausdorff
  have op : IsOpen (s.glue.old '' Uᶜ) := ReverseJoin.outside (asJoined s.glue D.compact)
    P.hs.compact.isClosed.isOpen_compl
    (disjoint_left.mpr fun _ h h' => h (P.hs.foot h'))
  have ev : ∀ᶠ p in 𝓝 z, ∃ l : complement b,
      s.glue.old (C.outgoing.map l.val) = g p := by
    filter_upwards [cg.preimage_mem_nhds (op.mem_nhds ⟨_,hu,ew⟩)] with p hp
    obtain ⟨u,hu',e⟩ := hp
    obtain ⟨v,rfl⟩ := (outsideEnd P.hs hu').mp ⟨_,e.symm⟩
    exact ⟨⟨v,(cutEq eb e).mpr (f p).property⟩,e⟩
  let d₀ : complement b := ⟨y,(cutEq eb ew).mpr (f z).property⟩
  have aux (p : S) : ∃ l : complement b, (∃ l : complement b,
      s.glue.old (C.outgoing.map l.val) = g p) → s.glue.old (C.outgoing.map l.val) = g p := by
    by_cases h : ∃ l : complement b, s.glue.old (C.outgoing.map l.val) = g p
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨d₀,fun e => (h e).elim⟩
  choose l hl using aux
  let u := C.outgoing.map ∘ Subtype.val ∘ l
  have eg : s.glue.old ∘ u =ᶠ[𝓝 z] g := ev.mono hl
  have hz : u z ∉ U := by rw [s.glue.oldEmb.injective (eg.eq_of_nhds.trans ew.symm)]; exact hu
  let v := E.outgoing.map ∘ t.endMap.keep ∘ l
  have ve (p) : v p = t.glue.old (u p) := t.oldEnd _
  have hv : v z ∉ t.glue.old '' U := by
    rw [ve]
    exact fun h => hz (t.glue.oldEmb.injective.mem_set_image.mp h)
  have eg' : P.R.afterRight.old ∘ v =ᶠ[𝓝 z] P.R.afterLeft.old ∘ g := by
    filter_upwards [eg] with p e
    exact (congrArg P.R.afterRight.old (ve p)).trans
      ((P.common _).symm.trans (congrArg P.R.afterLeft.old e))
  exact (DGlue.chartsCongr _ eg).symm.trans
    ((P.hs.unchanged _ hz n S u z rfl).symm.trans
      ((Prepared.paramPlots (faceParam C.outgoing) (faceEmbedding C.outgoing)
        (Subtype.val ∘ l) z).symm.trans
        ((t.endMap.keepSmooth _ n S l z rfl).trans
          ((Prepared.paramPlots (faceParam E.outgoing) (faceEmbedding E.outgoing)
            (t.endMap.keep ∘ l) z).trans
            ((P.R.rightSmooth _ hv n S v z rfl).trans (DGlue.chartsCongr _ eg'))))))

lemma nextStep (G : Face P.R.Z B) (hg : range G.map = P.total)
    (eb : D.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ b.a) :
    ∃ r : Step D.outgoing G b', r.glue.old = P.R.afterLeft.old ∧
      r.glue.block = P.R.afterLeft.block := by
  have := E.W.smooth.topologicalManifold.hausdorff
  have ho := (P.hs.compact.image t.glue.oldEmb.continuous).isClosed.isOpen_compl
  have oj := ReverseJoin.outside (asJoined P.R.afterRight P.R.compact) ho
    (disjoint_left.mpr (by
      rintro _ h ⟨p,rfl⟩
      exact h ⟨_,P.hs.foot (mem_range_self p),rfl⟩))
  obtain ⟨r,er,ef⟩ : ∃ r : Attachment D.W P.R.Z (D.outgoing.map ∘ b'.a),
      r.old = P.R.afterLeft.old ∧ r.block = P.R.afterLeft.block := by
    rw [eb]
    exact ⟨P.R.afterLeft,rfl,rfl⟩
  obtain ⟨u,hu⟩ := makeStep D.outgoing G E.outgoing r t.endMap
    P.R.afterRight.oldEmb ho oj P.R.rightSmooth
    (by rw [hg]; exact P.agree) P.safeInsert
    (fun p => by rw [t.newEnd,ef]; exact congrFun P.R.second _)
    (by rw [er,ef,hg]; exact P.totalRange eb)
    (by rw [er]; exact P.keptSmooth eb)
  exact ⟨u,hu ▸ er,hu ▸ ef⟩


lemma baseSmooth (x) (h : x ∈ (U ∪ V)ᶜ) :
    matchesAt (charts C.W.smooth) (charts P.R.Z.smooth) P.base x := by
  have hn : s.glue.old x ∉ s.glue.old '' V :=
    fun e => h (Or.inr (s.glue.oldEmb.injective.mem_set_image.mp e))
  intro _ S f z e
  exact (P.hs.unchanged _ (fun hx => h (Or.inl hx)) _ S f z e).trans
    (P.R.leftSmooth _ hn _ S (s.glue.old ∘ f) z (congrArg _ e))

lemma baseBoundary (x) (h : x ∈ (U ∪ V)ᶜ) :
    P.base x ∈ boundary P.R.Z.smooth ↔ x ∈ boundary C.W.smooth := by
  have hu : x ∉ U := fun hx => h (Or.inl hx)
  have hv : x ∉ V := fun hx => h (Or.inr hx)
  rw [P.R.bd]
  constructor
  · rintro (⟨y,⟨hy,_⟩,e⟩|⟨y,⟨hy,_⟩,e⟩)
    · exact (P.hs.boundary_eq _ hu).mp (P.R.afterLeft.oldEmb.injective e ▸ hy)
    · exact (P.ht.boundary_eq _ hv).mp
        (P.R.afterRight.oldEmb.injective (e.trans (P.common x)) ▸ hy)
  · intro hx
    exact Or.inl ⟨_,⟨(P.hs.boundary_eq _ hu).mpr hx,
      fun e => hv (s.glue.oldEmb.injective.mem_set_image.mp e)⟩,rfl⟩

lemma leftCollar (J : Collar A.smooth C.W C.incoming.map)
    (F : Face P.R.Z A) (hf : F.map = P.base ∘ C.incoming.map) :
    ∃ K : Collar A.smooth P.R.Z F.map, ∃ ε : ℝ, 0 < ε ∧ ε < J.width ∧ ε < K.width ∧
    ∀ x (s : Ico (0:ℝ) J.width) (t : Ico (0:ℝ) K.width), s.val < ε → s.val = t.val →
      P.base (J.j (x,s)) = K.j (x,t) := by
  have := A.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  have op := (P.hs.compact.union P.ht.compact).isClosed.isOpen_compl
  have sub : range C.incoming.map ⊆ (U ∪ V)ᶜ := by rintro _ ⟨x,rfl⟩; exact P.away x
  obtain ⟨b,hb,shorten⟩ := DCollar.shorten (X := A.toBody) J op sub
  obtain ⟨L,_,hL,eq⟩ := shorten b hb le_rfl
  have ob : IsOpen (P.base '' (U ∪ V)ᶜ) := by
    have o := ReverseJoin.outside (asJoined s.glue D.compact) op
      (disjoint_left.mpr fun _ h e => h (Or.inl (P.hs.foot e)))
    rw [base,image_comp]
    apply ReverseJoin.outside (asJoined P.R.afterLeft P.R.compact) o
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,e⟩
    exact hx (Or.inr (P.ht.foot ⟨y,s.glue.oldEmb.injective e⟩))
  let K : Collar A.smooth P.R.Z F.map :=
    { width := L.width
      pos := L.pos
      j := P.base ∘ L.j
      base := fun x => by rw [Function.comp_apply,L.base,hf]; rfl
      inward := fun p => (P.baseBoundary _ (hL (mem_range_self p))).trans (L.inward p)
      product := postOn (X := C.W) (W := P.R.Z) L.product
        (P.R.afterLeft.oldEmb.comp s.glue.oldEmb) ob P.baseSmooth (fun p => hL (mem_range_self p)) }
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min J.pos K.pos)
  refine ⟨K,ε,he,(lt_min_iff.mp he').1,(lt_min_iff.mp he').2,?_⟩
  intro x s t _ e
  obtain ⟨q,hq,eq'⟩ := eq (x,t)
  have es : s = q := Subtype.ext (e.trans hq.symm)
  subst s
  exact congrArg P.base eq'.symm

lemma order (F : Face P.R.Z A) (G : Face P.R.Z B)
    (hs : Disjoint (range F.incl) (range G.incl))
    (hc : range F.incl ∪ range G.incl = univ)
    (hf : F.map = P.base ∘ C.incoming.map) (hg : range G.map = P.total)
    (h : Disjoint (range a.a) (range b.a)) :
    PairOrder (C := C) (E := ⟨P.R.Z,P.R.compact,F,G,hs,hc⟩) a b P.base
      (P.R.afterLeft.old ∘ s.glue.block) P.R.afterLeft.block := by
  obtain ⟨b',eb⟩ := survivingFoot s b h
  obtain ⟨r,er,ef⟩ := P.nextStep G hg eb
  refine ⟨M,D,s,b',r,P.ls,?_,eb,?_,?_,ef.symm⟩
  · rw [er,← P.ls]
    exact hf.symm
  · rw [er]; rfl
  · rw [er]

include P in
lemma finish (J : Collar A.smooth C.W C.incoming.map)
    (h : Disjoint (range a.a) (range b.a)) :
    ∃ (B : Closed.{u} d) (Z : Cobordism A B) (K : Collared Z), ∃ f g l,
      PairOrder (C := C) (E := Z) a b f g l ∧ PairOrder (C := C) (E := Z) b a f l g ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < J.width ∧ ε < K.left.width ∧
        ∀ x (s : Ico (0:ℝ) J.width) (t : Ico (0:ℝ) K.left.width),
          s.val < ε → s.val = t.val → f (J.j (x,s)) = K.left.j (x,t) := by
  obtain ⟨b',eb⟩ := survivingFoot s b h
  have cv : IsCompact P.total := by
    have := M.closed.1
    have : CompactSpace (complement b') :=
      isCompact_iff_compactSpace.mp (open_foot b').isClosed_compl.isCompact
    rw [P.totalRange eb]
    have cf : Continuous (@free i j) := by unfold free wall; fun_prop
    exact (isCompact_range (P.R.afterLeft.oldEmb.continuous.comp
      ((faceEmbedding D.outgoing).continuous.comp continuous_subtype_val))).union
      (isCompact_range (P.R.afterLeft.blockEmb.continuous.comp cf))
  have pf := faceComposition (Y := P.R.Z) C.incoming
    (P.R.afterLeft.oldEmb.comp s.glue.oldEmb)
    (fun x => P.baseSmooth _ (P.away x)) (by rw [P.allBoundary]; exact subset_union_left)
  obtain ⟨B,F,G,hf,hg,hs,hc⟩ := residual P.R.Z P.R.compact pf cv P.totalAway P.allBoundary
  obtain ⟨K,hK⟩ := P.leftCollar J F hf
  obtain ⟨_,J',_⟩ := DCollar.disjoint F G hs
  refine ⟨B,⟨P.R.Z,P.R.compact,F,G,hs,hc⟩,⟨K,J'⟩,_,_,_,
    P.order F G hs hc hf hg h,?_,hK⟩
  have eb' : P.base = P.flip.base := P.R.base
  have hg' : range G.map = P.flip.total := hg.trans (union_comm ..)
  have hf' : F.map = P.flip.base ∘ C.incoming.map := by rw [← eb']; exact hf
  have ho := P.flip.order F G hs hc hf' hg' h.symm
  rw [eb',← P.R.second,P.R.first]
  exact ho
end Square
end Square


/-- Install both local traces in a single outgoing collar. Each order uses
the same residual face and the same two parametrized blocks. -/
theorem disjointOrders : interchangeType.{u} := by
  intro d k q i j A L C D a b h
  obtain ⟨H,S,T,hd,⟨R⟩⟩ := localPair D a b h
  obtain ⟨M,F,G,s,hf,es,ds,cs⟩ := S.marked
  obtain ⟨N,I,J,t,hi,et,dt,ct⟩ := T.marked
  let X : Cobordism A M := ⟨S.Z,S.compact,F,G,ds,cs⟩
  let Y : Cobordism A N := ⟨T.Z,T.compact,I,J,dt,ct⟩
  let P : Square (C := C) (D := X) (E := Y) s t (H.i '' S.V) (H.i '' T.V) :=
    ⟨by rw [es]; exact S.support,by rw [et]; exact T.support,hd,
     by rw [es]; exact hf.symm,by rw [et]; exact hi.symm,
     fun x => fun e => e.elim (S.incomingAway x) (T.incomingAway x),
     by rw [es,et]; exact R⟩
  exact P.finish D.left h

end JointTopology.Reorder

