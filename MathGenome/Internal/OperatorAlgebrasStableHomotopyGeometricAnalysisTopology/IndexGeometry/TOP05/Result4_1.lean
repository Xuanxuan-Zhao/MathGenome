import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.MinimalAxioms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.NormalTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_1

noncomputable section
open IndexGeometry.TOP05.BordismSpec IndexGeometry.TOP05.Result41Spec
namespace IndexGeometry.TOP05.Result41
universe u v w z
variable {g : StructureGroup} {n m : ℕ}
variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T]
variable {A B C : Cycle g n X} (f : C(X,S))

theorem mapParam {i : A.M ≃ B.M} (h : Param A B i) :
    Param (relabel f A) (relabel f B) i :=
  ⟨h.1,h.2.1,fun x => congrArg f (h.2.2 x)⟩

theorem mapStab (h : Stabilizes A B) : Stabilizes (relabel f A) (relabel f B) := by
  obtain ⟨i,p,k⟩ := h
  exact ⟨i,mapParam f p,k⟩

theorem mapStage (h : Enlarges A B) : Enlarges (relabel f A) (relabel f B) := by
  obtain ⟨i,p,k⟩ := h
  exact ⟨i,mapParam f p,k⟩

def mapComparison (h : Comparison A B) : Comparison (relabel f A) (relabel f B) := by
  induction h with
  | refl => exact .refl _
  | add e => exact .add (mapStab f e)
  | includeStage e => exact .includeStage (mapStage f e)
  | deform e => exact .deform { e with param := mapParam f e.param }
  | reverse _ ih => exact .reverse ih
  | compose _ _ ih jh => exact .compose ih jh

def mapTrace (W : Trace g n X) : Trace g n S := { W with label := f.comp W.label }

theorem mapCollar {W : Trace g n X} {t : ℝ} (h : Collar W A t) :
    Collar (mapTrace f W) (relabel f A) t := by
  obtain ⟨ε,l,r,d,q,k,h⟩ := h
  refine ⟨ε,l,r,d,q,k,fun s hs ht => ⟨(h s hs ht).1, fun x => ?_⟩⟩
  obtain ⟨w,a,b,c,e⟩ := (h s hs ht).2 x
  exact ⟨w,a,b,congrArg f c,e⟩

theorem mapBordant (h : Bordant A B) : Bordant (relabel f A) (relabel f B) := by
  obtain ⟨W⟩ := h
  exact ⟨⟨mapTrace f W.trace,_,_,mapComparison f W.left,mapComparison f W.right,
    mapCollar f W.bottom,mapCollar f W.top⟩⟩

def push : Classes g n X → Classes g n S :=
  Quot.lift (fun A => cls (relabel f A)) (fun _ _ h => Quot.sound (mapBordant f h))

theorem push_spec : Pushes (g := g) (n := n) f (push f) := fun _ => rfl

theorem push_id (x : Classes g n X) : push (ContinuousMap.id X) x = x :=
  Quot.inductionOn x fun _ => rfl

theorem push_comp (h : C(S,T)) (x : Classes g n X) :
    push (h.comp f) x = push h (push f x) :=
  Quot.inductionOn x fun _ => rfl

theorem mapComponent {i : A.M → B.M} (h : Component A B i) :
    Component (relabel f A) (relabel f B) i := by
  obtain ⟨e,d,q,k,h⟩ := h
  exact ⟨e,d,q,k,fun x => ⟨(h x).1,congrArg f (h x).2.1,(h x).2.2⟩⟩

theorem mapUnion (h : Union A B C) : Union (relabel f A) (relabel f B) (relabel f C) := by
  obtain ⟨P,Q,p,q,i,j,l,r,e⟩ := h
  exact ⟨_,_,p.map (mapComparison f),q.map (mapComparison f),i,j,
    mapComponent f l,mapComponent f r,e⟩

theorem mapProduct (h : C(Y,T)) {D : Cycle g m Y} {E : Cycle g (n+m) (X × Y)}
    (p : Product A D E) : Product (relabel f A) (relabel h D) (relabel (f.prodMap h) E) := by
  obtain ⟨P,Q,u,v,l,r,k,d,q,i,s,t,a⟩ := p
  exact ⟨_,_,mapStab f u,mapStab h v,l,r,k,d,q,i,s,t,
    fun x y => ⟨(a x y).1,congrArg (f.prodMap h) (a x y).2.1,(a x y).2.2⟩⟩

def HasUnions (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ A B : Cycle g n X, ∃ C, Union A B C

def HasProducts (g : StructureGroup) (n m : ℕ) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] := ∀ (A : Cycle g n X) (D : Cycle g m Y), ∃ E, Product A D E

theorem preserves_add (hu : HasUnions g n X) {a b} (ha : Adds a) (hb : Adds b)
    (x y : Classes g n X) : push f (a x y) = b (push f x) (push f y) := by
  induction x using Quot.inductionOn with | _ A =>
  induction y using Quot.inductionOn with | _ B =>
  obtain ⟨C,h⟩ := hu A B
  exact (congrArg (push f) (ha A B C h)).trans (hb _ _ _ (mapUnion f h)).symm

theorem natural_of_products
    (hex : ∀ {g n m} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y],
      HasProducts g n m X Y) : Result41Spec.natural.{u,v,w,z} := by
  intro g n m X Y S T _ _ _ _ f h c d p q r hc hd hp hq hr x y
  induction x using Quot.inductionOn with | _ A =>
  induction y using Quot.inductionOn with | _ B =>
  obtain ⟨E,H⟩ := hex A B
  change r (c (cls A) (cls B)) = d (p (cls A)) (q (cls B))
  rw [hc A B E H,hr,hp,hq,hd _ _ _ (mapProduct f h H)]

open NormalTransport NormalTransport.Stages Filter
open scoped Manifold ContDiff

theorem exact_cls : cls A = cls B ↔ Bordant A B := by
  let s : Setoid (Cycle g n X) := ⟨Bordant,equivalence⟩
  exact ⟨fun h => @Quotient.exact _ s A B h, Quot.sound⟩

theorem evenStages : Result41Spec.evenStages.{u} := by
  intro g n X _ A k
  obtain ⟨i,j,hi,_,hr,_⟩ := large A (le_max_left A.q k)
  have he : Even (A.r + i) := hr.symm ▸ even_two_mul _
  refine ⟨_,grows A hi,?_,he,fun m => (he.mul_right m).neg_one_pow⟩
  change k ≤ A.r + i
  omega

open SmoothManifolds.ModelData
def flatModel (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  let P : PartialEquiv (ModelSpace n .euclidean) (Euclidean n) := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,trivial⟩
    source := Set.univ
    target := Set.univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun _ _ => rfl
    right_inv' := fun _ _ => rfl }
  ModelWithCorners.ofConvexRange P rfl (convex_univ) continuous_subtype_val
    (continuous_id.subtype_mk _) (by simp [P])

abbrev void (n : ℕ) : GEO12.Manifold :=
  Collars.fromAtlas (X := _root_.Empty) (flatModel n) (fun _ => rfl) ∅
    ⟨(fun x => nomatch x),fun _ h => False.elim h⟩

def zeroCycle (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :
    Cycle g n X where
  M := void n
  dim := rfl
  closed := ⟨(inferInstance : CompactSpace _root_.Empty), Set.eq_empty_of_forall_notMem fun x => nomatch x⟩
  label := ⟨(fun x => nomatch x),continuous_iff_continuousAt.mpr (fun x => nomatch x)⟩
  r := 0
  d := n
  q := 0
  size := rfl
  fits := le_rfl
  unitaryStage _ := ⟨Even.zero,Even.zero⟩
  framedStage _ := rfl
  emb := _root_.Empty.elim
  embedded := ⟨(fun x => nomatch x),
    ((show Continuous (@_root_.Empty.elim (V n)) from continuous_of_discreteTopology).isClosedEmbedding
      (fun x => nomatch x)).isEmbedding, fun x => nomatch x⟩
  data := fun x => nomatch x
  normal := fun x => nomatch x
  regular := fun x => nomatch x

theorem stable_empty (a : BordismSpec.Empty A) (b : BordismSpec.Empty B) : Stable A B := by
  obtain ⟨k,⟨P,p⟩,⟨Q,q⟩⟩ := ((cofinal A).and (cofinal B)).exists
  have e : P.r = Q.r := p.1.trans q.1.symm
  have l : P.q = Q.q := p.2.1.trans q.2.1.symm
  apply stableEquivalence.trans p.stable
  refine stableEquivalence.trans ?_ (stableEquivalence.symm q.stable)
  obtain ⟨_,⟨i,_⟩,⟨j,_⟩⟩ := p.2.2
  obtain ⟨_,⟨u,_⟩,⟨v,_⟩⟩ := q.2.2
  have : IsEmpty A.M := a
  have : IsEmpty B.M := b
  have : IsEmpty P.M := Function.isEmpty (i.trans j).symm
  have : IsEmpty Q.M := Function.isEmpty (u.trans v).symm
  exact ⟨.deform { stationary P with
    u := Equiv.equivOfIsEmpty _ _
    param := ⟨fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
    hd := by rw [P.size,Q.size,e]
    hq := l
    hr := e
    finish := fun x => isEmptyElim x }⟩

theorem cls_stable (h : Stable A B) : cls A = cls B :=
  exact_cls.mpr ((ends h.some (.refl B)).mpr (reflexivity B))

theorem add_empty (A : Cycle g n X) (b : BordismSpec.Empty B) : Union A B A := by
  let Z := emptyLike A
  let i : Z.M → A.M := _root_.Empty.elim
  refine ⟨A,Z,stableEquivalence.refl _,stable_empty b (show IsEmpty _root_.Empty from inferInstance),
    id,i,⟨⟨⟨contMDiff_id,?_⟩,Topology.IsEmbedding.id⟩,rfl,rfl,rfl,
      fun x => ⟨rfl,rfl,DeformationTrace.carries_id _⟩⟩,
    ⟨⟨⟨(fun x => _root_.Empty.elim x),(fun x => _root_.Empty.elim x)⟩,?_⟩,rfl,rfl,rfl,(fun x => _root_.Empty.elim x)⟩,?_,?_⟩
  · intro x
    rw [mfderiv_id]
    exact Function.injective_id
  · exact ((show Continuous (@_root_.Empty.elim A.M) from continuous_of_discreteTopology).isClosedEmbedding
      (fun x => nomatch x)).isEmbedding
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl h
    · exact _root_.Empty.elim y
    · exact _root_.Empty.elim x
    · exact _root_.Empty.elim x
  · exact fun x => ⟨.inl x,rfl⟩

theorem union_comm (h : Union A B C) : Union B A C := by
  obtain ⟨P,Q,p,q,i,j,l,r,b⟩ := h
  refine ⟨Q,P,q,p,j,i,r,l,?_⟩
  have e : Sum.elim j i = Sum.elim i j ∘ Equiv.sumComm Q.M P.M := by
    funext x; cases x <;> rfl
  rw [e]
  exact b.comp (Equiv.sumComm _ _).bijective

/- Closed summands may have different model kinds. Use their extended charts in a single Euclidean atlas. -/
namespace Join
open GEO12 SmoothManifolds.AtlasData Topology Set
variable {M N W : Manifold} {D : Type} [TopologicalSpace D] {i : M → D}

abbrev H (n : ℕ) := ModelSpace n .euclidean
instance (n : ℕ) : Nonempty (H n) := ⟨⟨0,trivial⟩⟩

def wrap (n : ℕ) : Euclidean n ≃ₜ H n :=
  ⟨⟨fun v => ⟨v,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
    continuous_id.subtype_mk _,continuous_subtype_val⟩

def castE {d n : ℕ} (h : d = n) : Euclidean d ≃ₜ Euclidean n := by
  subst n; exact Homeomorph.refl _

def patch (hm : Closed M) (h : M.dim = n) (hi : IsOpenEmbedding i) (x : M) :
    ModelChart n .euclidean D :=
  ((Collars.fullChart hm x).trans
    ((castE h).trans (wrap n)).toOpenPartialHomeomorph).lift_openEmbedding hi

theorem patch_val (hm : Closed M) (hi : IsOpenEmbedding i) (x y : M) :
    (patch hm rfl hi x (i y)).val = extChartAt M.model x y := by
  unfold patch
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem patch_mem (hm : Closed M) (h : M.dim = n) (hi : IsOpenEmbedding i) (x : M) :
    i x ∈ (patch hm h hi x).source :=
  ⟨x,⟨mem_extChartAt_source x,trivial⟩,rfl⟩

theorem overlap (hm : Closed M) (h : M.dim = n) (hi : IsOpenEmbedding i) (x y : M)
    (z : D) (hx : z ∈ (patch hm h hi x).source) (hy : z ∈ (patch hm h hi y).source) :
    Collars.ExtendsAt (patch hm h hi x) (patch hm h hi y) z := by
  subst n
  obtain ⟨u,⟨hu,_⟩,rfl⟩ := hx
  obtain ⟨v,⟨hv,_⟩,eq⟩ := hy
  obtain rfl := hi.injective eq
  let e := Collars.fullChart hm x
  let d := Collars.fullChart hm y
  refine ⟨(e.symm.trans d).source,(e.symm.trans d).open_source,?_,d ∘ e.symm,
    Collars.full_change hm x y,?_⟩
  · rw [patch_val]
    refine ⟨e.map_source hu,?_⟩
    change e.symm (e _) ∈ d.source
    rw [e.left_inv hu]
    exact hv
  · rw [← hi.map_nhds_eq,eventually_map]
    filter_upwards [e.open_source.mem_nhds hu] with a ha
    rw [patch_val,patch_val]
    exact congrArg d (e.left_inv ha)

variable (hm : Closed M) (hn : Closed N) (a : M.dim = n) (b : N.dim = n)
def charts : Set (ModelChart n .euclidean (M ⊕ N)) :=
  range (patch hm a IsOpenEmbedding.inl) ∪ range (patch hn b IsOpenEmbedding.inr)

theorem atlas_ok : IsContDiffAtlas ⊤ (charts hm hn a b) := by
  apply Collars.atlas_of_extends
  · rintro (x|x)
    · exact ⟨_,.inl ⟨x,rfl⟩,patch_mem hm a _ x⟩
    · exact ⟨_,.inr ⟨x,rfl⟩,patch_mem hn b _ x⟩
  rintro _ (⟨x,rfl⟩|⟨x,rfl⟩) _ (⟨y,rfl⟩|⟨y,rfl⟩) z h k
  · exact overlap hm a _ x y z h k
  · obtain ⟨u,_,rfl⟩ := h
    obtain ⟨v,_,e⟩ := k
    cases e
  · obtain ⟨u,_,rfl⟩ := h
    obtain ⟨v,_,e⟩ := k
    cases e
  · exact overlap hn b _ x y z h k

abbrev space : Manifold := Collars.fromAtlas (flatModel n) (fun _ => rfl) _ (atlas_ok hm hn a b)

theorem closed : Closed (space hm hn a b) := by
  have := hm.1
  have := hn.1
  have : (space hm hn a b).model.Boundaryless :=
    ⟨Set.eq_univ_of_forall fun v => ⟨⟨v,trivial⟩,rfl⟩⟩
  exact ⟨(inferInstance : CompactSpace (M ⊕ N)),ModelWithCorners.Boundaryless.boundary_eq_empty⟩

theorem patch_coord (h : M.dim = n) (hi : IsOpenEmbedding i) (x y : M) :
    (patch hm h hi x (i y)).val = castE h (extChartAt M.model x y) := by
  subst n
  exact patch_val hm hi x y

theorem smooth_cast {d n : ℕ} (h : d = n) : ContDiff ℝ ∞ (castE h) := by
  subst n; exact contDiff_id

variable {j : M → W} (h : M.dim = W.dim) (hj : IsOpenEmbedding j)
variable {D' : Type} [TopologicalSpace D'] [T2Space D'] [SecondCountableTopology D']
  {S : Set (ModelChart n .euclidean D')} (hs : IsContDiffAtlas ⊤ S)
  {j' : M → D'} (hj' : IsOpenEmbedding j') (mem : ∀ x, patch hm a hj' x ∈ S)
abbrev built := Collars.fromAtlas (flatModel n) (fun _ => rfl) S hs

theorem cast_left {d n : ℕ} (q : d = n) : Function.LeftInverse (castE q.symm) (castE q) := by
  subst n; exact fun _ => rfl

include mem in
theorem regular : Embedding M (built hs) j' := by
  let ch : ChartedSpace (ModelSpace (built hs).dim (built hs).kind) D' := (built hs).charts
  suffices ∀ x : M, ContMDiffAt M.model (built hs).model ∞ j' x ∧
      Function.Injective (mfderiv M.model (built hs).model j' x) from
    ⟨⟨fun x => (this x).1,fun x => (this x).2⟩,hj'.isEmbedding⟩
  intro x
  obtain ⟨sm,inj⟩ := Collars.regular_reparam (I := M.model) (x := x)
    (smooth_cast a) (smooth_cast a.symm) (cast_left a)
  exact Collars.chart_criterion (built hs) (f := j') hj'.continuous.continuousAt
    (mem x) (patch_mem hm a hj' x) sm (Eventually.of_forall (patch_coord hm a hj' x)) inj

include mem in
theorem smooth_side {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] {H : Type} [TopologicalSpace H]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace H Z] {I : ModelWithCorners ℝ L H}
    (F : built hs → Z) (x : M)
    (s : ContMDiff M.model I ∞ (F ∘ j')) :
    ContMDiffAt (built hs).model I ∞ F (j' x) := by
  let e := patch hm a hj' x
  let ch : ChartedSpace (ModelSpace (built hs).dim (built hs).kind) D' := (built hs).charts
  let ch' : ChartedSpace (ModelSpace n .euclidean) D' := (built hs).charts
  have he : e ∈ IsManifold.maximalAtlas (built hs).model ∞ (built hs).carrier :=
    IsManifold.subset_maximalAtlas (mem x)
  have sm := e.contMDiffAt_extend he (patch_mem hm a hj' x)
  let u := (castE a).symm
  have hu : ContDiff ℝ ∞ u := by
    have aux {l r : ℕ} (q : l = r) : ContDiff ℝ ∞ (castE q).symm := by subst r; exact contDiff_id
    exact aux a
  let g := u ∘ e.extend (built hs).model
  have eq (y : M) : g (j' y) = extChartAt M.model x y := by
    change (castE a).symm (patch hm a hj' x (j' y)).val = _
    rw [patch_coord,(castE a).symm_apply_apply]
  have hg : ContMDiffAt (built hs).model 𝓘(ℝ,Euclidean M.dim) ∞ g (j' x) :=
    (hu.contMDiff _).comp _ sm
  let c := Collars.fullChart hm x
  have hc : g (j' x) ∈ c.target := by rw [eq]; exact c.map_source (mem_extChartAt_source x)
  have t : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ c.symm (g (j' x)) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (c.open_target.mem_nhds hc)
  apply ((s _).comp _ (t.comp _ hg)).congr_of_eventuallyEq
  unfold Filter.EventuallyEq
  rw [← hj'.map_nhds_eq,eventually_map]
  filter_upwards [c.open_source.mem_nhds (show x ∈ c.source from mem_extChartAt_source x)] with y hy
  simp only [Function.comp_apply,eq]
  exact congrArg (F ∘ j') (c.left_inv hy).symm

variable {d q r : ℕ}

theorem sum_family {P : M → Datum g r d q} {Q : N → Datum g r d q}
    (hp : Family P) (hq : Family Q) : Family (Sum.elim P Q) := by
  apply IsotopyLift.family_local
  rintro (x|y)
  · let f : M ⊕ N → M := Sum.elim id (fun _ => x)
    refine ⟨P ∘ f,DeformationTrace.family_comp hp (continuous_id.sumElim continuous_const),?_⟩
    unfold EventuallyEq
    rw [← IsOpenEmbedding.inl.map_nhds_eq,eventually_map]
    exact Eventually.of_forall fun _ => rfl
  · let f : M ⊕ N → N := Sum.elim (fun _ => y) id
    refine ⟨Q ∘ f,DeformationTrace.family_comp hq (continuous_const.sumElim continuous_id),?_⟩
    unfold EventuallyEq
    rw [← IsOpenEmbedding.inr.map_nhds_eq,eventually_map]
    exact Eventually.of_forall fun _ => rfl

theorem left : Embedding M (space hm hn a b) Sum.inl :=
  regular hm a (atlas_ok hm hn a b) IsOpenEmbedding.inl (fun x => .inl ⟨x,rfl⟩)

theorem right : Embedding N (space hm hn a b) Sum.inr :=
  regular hn b (atlas_ok hm hn a b) IsOpenEmbedding.inr (fun x => .inr ⟨x,rfl⟩)

theorem sum_emb {P : M → Datum g r d q} {Q : N → Datum g r d q}
    {u : M → V d} {v : N → V d} (hu : Embedded M u) (hv : Embedded N v)
    (hp : ∀ x, NormalAt M u x (P x)) (hq : ∀ y, NormalAt N v y (Q y))
    (dis : ∀ x y, u x ≠ v y) :
    Embedded (space hm hn a b) (Sum.elim u v) ∧
    ∀ z, NormalAt (space hm hn a b) (Sum.elim u v) z (Sum.elim P Q z) := by
  let W := space hm hn a b
  let F : W → V d := Sum.elim u v
  have hs : ContMDiff W.model 𝓘(ℝ,V d) ∞ F := by
    rintro (x|y)
    · exact smooth_side (I := 𝓘(ℝ,V d)) hm a (atlas_ok hm hn a b) IsOpenEmbedding.inl (fun x => .inl ⟨x,rfl⟩) F x hu.1
    · exact smooth_side (I := 𝓘(ℝ,V d)) hn b (atlas_ok hm hn a b) IsOpenEmbedding.inr (fun x => .inr ⟨x,rfl⟩) F y hv.1
  have he : Function.Injective F := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (hu.2.1.injective e)
    · exact (dis x y e).elim
    · exact (dis y x e.symm).elim
    · exact congrArg Sum.inr (hv.2.1.injective e)
  have aux : ∀ z : W, Function.Injective (mfderiv W.model 𝓘(ℝ,V d) F z) ∧
      NormalAt W F z (Sum.elim P Q z) := by
    rintro (x|y)
    · exact sideRegular (left hm hn a b) a (f := F) hs hu x (hp x)
    · exact sideRegular (right hm hn a b) b (f := F) hs hv y (hq y)
  have : CompactSpace W := (closed hm hn a b).1
  exact ⟨⟨hs,(hs.continuous.isClosedEmbedding he).isEmbedding,fun z => (aux z).1⟩,fun z => (aux z).2⟩
end Join

open Rounded

abbrev shifted (A : Cycle g n X) (z : ℝ) : Cycle g n X :=
  { front A with emb := fun x => position (A.emb x) z
                 embedded := (posReg A z).1
                 normal := (posReg A z).2 }

theorem shift_stable (A : Cycle g n X) (z : ℝ) : Stable A (shifted A z) := by
  apply stableEquivalence.trans (frontStable A)
  refine ⟨.deform { stationary (front A) with
    path := fun t => position (A.emb t.2) (t.1*z)
    smooth := ?_
    slices := fun t => (posReg A (t.val*z)).1
    normal := fun t => (posReg A (t.val*z)).2
    start := fun _ => ⟨by simp [front],rfl⟩
    finish := fun _ => ⟨by rw [one_mul]; rfl,DeformationTrace.carries_id _⟩ }⟩
  apply ContMDiff.contMDiffOn
  apply contMDiff_pi_module_iff.mpr
  intro i
  unfold position
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (contMDiff_pi_module_iff.mp A.embedded.1 i).comp contMDiff_snd
  | right i =>
    simp only [Fin.append_right]
    fin_cases i
    · exact contMDiff_const
    · exact contMDiff_fst.mul contMDiff_const

def Split (A B C : Cycle g n X) :=
  ∃ i : A.M → C.M, ∃ j : B.M → C.M, Component A C i ∧ Component B C j ∧
    Function.Bijective (Sum.elim i j)

theorem component_of {i : A.M → B.M} (hs : GEO12.Smooth A.M B.M i)
    (hd : A.d = B.d) (hq : A.q = B.q) (hr : A.r = B.r)
    (h : ∀ x, B.emb (i x) = resize hd (A.emb x) ∧ B.label (i x) = A.label x ∧
      Carries (A.data x) (B.data (i x)) (resize hd) (resize hq)) : Component A B i := by
  have : CompactSpace A.M := A.closed.1
  have resize_smooth {d e : ℕ} (h : d = e) : ContDiff ℝ ∞ (resize h) := by
    subst e; exact contDiff_id
  have resize_inv {d e : ℕ} (h : d = e) (v : V d) : resize h.symm (resize h v) = v := by
    subst e; rfl
  let f := resize hd.symm ∘ B.emb
  have he : A.emb = f ∘ i := funext fun x => by
    change A.emb x = resize hd.symm (B.emb (i x))
    rw [(h x).1,resize_inv]
  have hf : ContMDiff B.M.model 𝓘(ℝ,V A.d) ∞ f :=
    (resize_smooth hd.symm).comp_contMDiff B.embedded.1
  have hin := A.embedded.2
  rw [he] at hin
  refine ⟨⟨⟨hs,?_⟩,(hs.continuous.isClosedEmbedding (Function.Injective.of_comp hin.1.injective)).isEmbedding⟩,
    hd,hq,hr,h⟩
  intro x
  have e := hin.2 x
  rw [mfderiv_comp x (hf.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)] at e
  intro v w eq
  exact e (by simp only [ContinuousLinearMap.comp_apply,eq])

/- A smooth map from each summand into a common cycle gives an embedding of their union when the specified ambient coordinates agree. -/
def Fold (A B Z : Cycle g n X) :=
  ∀ (T : Cycle g n X) (i : A.M → T.M) (j : B.M → T.M),
    Component A T i → Component B T j →
      ∃ k : Z.M → T.M, Component Z T k ∧ Set.range k = Set.range i ∪ Set.range j

theorem separated (A B : Cycle g n X) (hr : A.r = B.r) (hq : A.q = B.q)
    (hd : A.d = B.d) (dis : ∀ x y, resize hd (A.emb x) ≠ B.emb y) :
    ∃ C, Split A B C ∧ Fold A B C := by
  rcases A with ⟨M,a,hm,l,r,d,q,size,fits,un,fr,u,hu,P,hp,rp⟩
  rcases B with ⟨N,b,hn,k,s,e,p,_,_,_,_,v,hv,Q,hq',rq⟩
  change r = s at hr
  change q = p at hq
  change d = e at hd
  subst s p e
  have hs := Join.sum_emb hm hn a b hu hv hp hq' dis
  let Z : Cycle g n X := {
    M := Join.space hm hn a b
    dim := rfl
    closed := Join.closed hm hn a b
    label := ⟨Sum.elim l k,l.continuous.sumElim k.continuous⟩
    r := r
    d := d
    q := q
    size := size
    fits := fits
    unitaryStage := un
    framedStage := fr
    emb := Sum.elim u v
    embedded := hs.1
    data := Sum.elim P Q
    normal := hs.2
    regular := Join.sum_family (M := M) (N := N) rp rq }
  refine ⟨Z,⟨Sum.inl,Sum.inr,⟨Join.left hm hn a b,rfl,rfl,rfl,
      fun x => ⟨rfl,rfl,DeformationTrace.carries_id _⟩⟩,
    ⟨Join.right hm hn a b,rfl,rfl,rfl,fun x => ⟨rfl,rfl,DeformationTrace.carries_id _⟩⟩,?_⟩,?_⟩
  · have eq : Sum.elim (@Sum.inl M N) Sum.inr = id := by funext x; cases x <;> rfl
    exact eq.symm ▸ Function.bijective_id
  intro T i j ci cj
  obtain ⟨hi,hd,ht,hr,pi⟩ := ci
  obtain ⟨hj,hd',ht',hr',pj⟩ := cj
  let F : Z.M → T.M := Sum.elim i j
  have sm : GEO12.Smooth Z.M T.M F := by
    rintro (x|y)
    · exact Join.smooth_side (I := T.M.model) hm a (Join.atlas_ok hm hn a b)
        Topology.IsOpenEmbedding.inl (fun x => .inl ⟨x,rfl⟩) F x hi.1.1
    · exact Join.smooth_side (I := T.M.model) hn b (Join.atlas_ok hm hn a b)
        Topology.IsOpenEmbedding.inr (fun x => .inr ⟨x,rfl⟩) F y hj.1.1
  refine ⟨F,component_of sm hd ht hr ?_,?_⟩
  · rintro (x|y)
    · exact pi x
    · exact pj y
  · ext x
    constructor
    · rintro ⟨(y|y),rfl⟩
      · exact .inl ⟨y,rfl⟩
      · exact .inr ⟨y,rfl⟩
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
      · exact ⟨.inl y,rfl⟩
      · exact ⟨.inr y,rfl⟩


theorem pos_disjoint {d e : ℕ} (h : d = e) (x : V d) (y : V e) :
    resize (congrArg (·+2) h) (position x 0) ≠ position y 1 := by
  subst e
  exact fun p => zero_ne_one (pos_inj p).2

theorem unions : HasUnions g n X := by
  intro A B
  obtain ⟨k,⟨P,p⟩,⟨Q,q⟩⟩ := ((cofinal A).and (cofinal B)).exists
  have hr := p.1.trans q.1.symm
  have hq := p.2.1.trans q.2.1.symm
  have hd : P.d = Q.d := by rw [P.size,Q.size,hr]
  obtain ⟨C,h,_⟩ := separated (front P) (shifted Q 1) (congrArg (·+2) hr)
    (congrArg (·+2) hq) (congrArg (·+2) hd) (fun x y => pos_disjoint hd (P.emb x) (Q.emb y))
  exact ⟨C,_,_,stableEquivalence.trans p.stable (frontStable P),
    stableEquivalence.trans q.stable (shift_stable Q 1),h⟩

theorem functorLaw : Result41Spec.functorLaw.{u,v} := by
  intro g n X Y _ _ f
  exact ⟨push f,push_spec f,fun _ _ a b => preserves_add f unions a b⟩

theorem resize_comp {d e l : ℕ} (a : d = e) (b : e = l) :
    resize b ∘ resize a = resize (a.trans b) := by subst e l; rfl

theorem component_trans {i : A.M → B.M} {j : B.M → C.M}
    (a : Component A B i) (b : Component B C j) : Component A C (j ∘ i) := by
  obtain ⟨hi,d,q,r,h⟩ := a
  obtain ⟨hj,e,p,s,k⟩ := b
  refine component_of (hj.1.1.comp hi.1.1) (d.trans e) (q.trans p) (r.trans s) ?_
  intro x
  refine ⟨?_,(k _).2.1.trans (h x).2.1,?_⟩
  · rw [Function.comp_apply,(k _).1,(h x).1,← Function.comp_apply (f := resize e),resize_comp]
  · simpa only [resize_comp,Function.comp_apply] using Stages.compose (h x).2.2 (k (i x)).2.2

def Apart (A B : Cycle g n X) :=
  A.r = B.r ∧ A.q = B.q ∧ ∃ d : A.d = B.d, ∀ x y, resize d (A.emb x) ≠ B.emb y

theorem Apart.split (h : Apart A B) : ∃ C, Split A B C ∧ Fold A B C :=
  separated A B h.1 h.2.1 h.2.2.choose h.2.2.choose_spec

theorem Apart.shifts {k : ℕ} {P Q : Cycle g n X} (p : Upgrade A P k) (q : Upgrade B Q k)
    {s t : ℝ} (ne : s ≠ t) : Apart (shifted P s) (shifted Q t) := by
  have hr := p.1.trans q.1.symm
  have hq := p.2.1.trans q.2.1.symm
  have hd : P.d = Q.d := by rw [P.size,Q.size,hr]
  have aux {d e : ℕ} (h : d = e) (v : V d) (w : V e) :
      resize (congrArg (·+2) h) (position v s) ≠ position w t := by
    subst e; exact fun e => ne (pos_inj e).2
  exact ⟨congrArg (·+2) hr,congrArg (·+2) hq,congrArg (·+2) hd,
    fun x y => aux hd (P.emb x) (Q.emb y)⟩

theorem Split.apart {D : Cycle g n X} (s : Split A B D) (a : Apart A C) (b : Apart B C) :
    Apart D C := by
  obtain ⟨i,j,⟨_,d,q,r,h⟩,⟨_,e,_,_,k⟩,bij⟩ := s
  obtain ⟨u,v,l,f⟩ := a
  obtain ⟨_,_,m,g⟩ := b
  let z := d.symm.trans l
  refine ⟨r.symm.trans u,q.symm.trans v,z,?_⟩
  intro x y
  obtain ⟨(w|w),rfl⟩ := bij.2 x
  · change resize z (D.emb (i w)) ≠ _
    rw [(h w).1,← Function.comp_apply (f := resize z),resize_comp]
    exact f w y
  · change resize z (D.emb (j w)) ≠ _
    rw [(k w).1,← Function.comp_apply (f := resize z),resize_comp]
    exact g w y

theorem Split.union (s : Split A B C) : Union A B C :=
  ⟨_,_,stableEquivalence.refl _,stableEquivalence.refl _,s⟩

theorem regroup_bijective {P Q R D E F : Type} {i : P → D} {j : Q → D}
    {k : D → E} {l : R → E} {f : F → E}
    (b : Function.Bijective (Sum.elim i j)) (c : Function.Bijective (Sum.elim k l))
    (inj : Function.Injective f)
    (ran : Set.range f = Set.range (k ∘ j) ∪ Set.range l) :
    Function.Bijective (Sum.elim (k ∘ i) f) := by
  have ki : Function.Injective k := fun _ _ e => Sum.inl.inj (c.1 (a₁ := .inl _) (a₂ := .inl _) e)
  have ii : Function.Injective i := fun _ _ e => Sum.inl.inj (b.1 (a₁ := .inl _) (a₂ := .inl _) e)
  have dis (x : P) (y : F) : k (i x) ≠ f y := by
    intro he
    have h : k (i x) ∈ Set.range f := ⟨y,he.symm⟩
    rw [ran] at h
    rcases h with ⟨z,hz⟩|⟨z,hz⟩
    · cases b.1 (a₁ := .inr z) (a₂ := .inl x) (ki hz)
    · cases c.1 (a₁ := .inr z) (a₂ := .inl (i x)) hz
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (ii (ki e))
    · exact (dis x y e).elim
    · exact (dis y x e.symm).elim
    · exact congrArg Sum.inr (inj e)
  · have right (x : E) (hx : x ∈ Set.range (k ∘ j) ∪ Set.range l) :
        ∃ y, Sum.elim (k ∘ i) f y = x := by
      rw [← ran] at hx
      obtain ⟨y,rfl⟩ := hx
      exact ⟨.inr y,rfl⟩
    intro x
    obtain ⟨(z|z),rfl⟩ := c.2 x
    · obtain ⟨(w|w),rfl⟩ := b.2 z
      · exact ⟨.inl w,rfl⟩
      · exact right _ (.inl ⟨w,rfl⟩)
    · exact right _ (.inr ⟨z,rfl⟩)

theorem regroup {D E F : Cycle g n X} (ab : Split A B D) (dc : Split D C E)
    (bc : Fold B C F) : Split A F E := by
  obtain ⟨i,j,hi,hj,p⟩ := ab
  obtain ⟨k,l,hk,hl,q⟩ := dc
  obtain ⟨f,hf,r⟩ := bc E _ _ (component_trans hj hk) hl
  exact ⟨_,_,component_trans hi hk,hf,regroup_bijective p q hf.1.2.injective r⟩

theorem associative {a : Classes g n X → Classes g n X → Classes g n X} (ha : Adds a) :
    ∀ x y z, a (a x y) z = a x (a y z) := by
  intro x y z
  induction x using Quot.inductionOn with | _ A =>
  induction y using Quot.inductionOn with | _ B =>
  induction z using Quot.inductionOn with | _ C =>
  obtain ⟨k,⟨P,p⟩,⟨Q,q⟩,⟨R,r⟩⟩ := ((cofinal A).and ((cofinal B).and (cofinal C))).exists
  have ab := Apart.shifts p q zero_ne_one
  have ac := Apart.shifts p r (show (0 : ℝ) ≠ 2 by norm_num)
  have bc := Apart.shifts q r (show (1 : ℝ) ≠ 2 by norm_num)
  obtain ⟨D,h,_⟩ := ab.split
  obtain ⟨E,l,_⟩ := (h.apart ac bc).split
  obtain ⟨F,t,u⟩ := bc.split
  change a (a (cls A) (cls B)) (cls C) = a (cls A) (a (cls B) (cls C))
  rw [cls_stable (stableEquivalence.trans p.stable (shift_stable P 0)),
      cls_stable (stableEquivalence.trans q.stable (shift_stable Q 1)),
      cls_stable (stableEquivalence.trans r.stable (shift_stable R 2)),
      ha _ _ _ h.union,ha _ _ _ l.union,ha _ _ _ t.union,ha _ _ _ (regroup h l u).union]

theorem commutative {a : Classes g n X → Classes g n X → Classes g n X} (ha : Adds a) :
    ∀ x y, a x y = a y x := by
  intro x y
  induction x using Quot.inductionOn with | _ A =>
  induction y using Quot.inductionOn with | _ B =>
  obtain ⟨C,h⟩ := unions A B
  exact (ha A B C h).trans (ha B A C (union_comm h)).symm

theorem group_of_adds {a : Classes g n X → Classes g n X → Classes g n X} (ha : Adds a) :
    ∃ G : AddCommGroup (Classes g n X),
      letI := G
      Adds (g := g) (n := n) (X := X) (· + ·) ∧
      ∀ Z : Cycle g n X, BordismSpec.Empty Z → cls Z = 0 := by
  let Z := zeroCycle g n X
  have hZ : BordismSpec.Empty Z := (inferInstance : IsEmpty _root_.Empty)
  have hz : ∀ x, a (cls Z) x = x :=
    fun x => Quot.inductionOn x fun A => ha Z A A (union_comm (add_empty A hZ))
  have neg : ∀ x, ∃ y, a y x = cls Z := by
    intro x
    induction x using Quot.inductionOn with | _ A =>
    obtain ⟨B,C,D,h,e,_,T,_,l,r⟩ := NormalTransport.inverse A
    have eq : cls C = cls D := exact_cls.mpr (Direct.bordant ⟨T,l,r⟩)
    exact ⟨cls B,(ha B A C (union_comm h)).trans (eq.trans (cls_stable (stable_empty e hZ)))⟩
  let : Add (Classes g n X) := ⟨a⟩
  let : Zero (Classes g n X) := ⟨cls Z⟩
  let : Neg (Classes g n X) := ⟨fun x => (neg x).choose⟩
  let G : AddCommGroup (Classes g n X) :=
    { AddGroup.ofLeftAxioms (associative ha) hz (fun x => (neg x).choose_spec) with
      add_comm := commutative ha }
  exact ⟨G,ha,fun _ h => cls_stable (stable_empty h hZ)⟩

def UnionCompatible (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ {A B C D E F : Cycle g n X}, Split A B C → Split D E F →
    Bordant A D → Bordant B E → Bordant C F

theorem union_descends (hu : UnionCompatible g n X) :
    ∃ a : Classes g n X → Classes g n X → Classes g n X, Adds a := by
  let rep (x : Classes g n X) := Quot.out x
  have hr (x : Classes g n X) : cls (rep x) = x := Quot.out_eq x
  refine ⟨fun x y => cls (unions (rep x) (rep y)).choose,?_⟩
  intro A B C h
  obtain ⟨D,E,d,e,k⟩ := h
  obtain ⟨P,Q,p,q,l⟩ := (unions (rep (cls A)) (rep (cls B))).choose_spec
  exact exact_cls.mpr (hu l k
    (exact_cls.mp ((cls_stable p).symm.trans ((hr _).trans (cls_stable d))))
    (exact_cls.mp ((cls_stable q).symm.trans ((hr _).trans (cls_stable e)))))

theorem group_of_compatibility
    (hu : ∀ {g n} {X : Type u} [TopologicalSpace X], UnionCompatible g n X) :
    Result41Spec.groupLaw.{u} := by
  intro g n X _
  obtain ⟨a,h⟩ := union_descends (hu (g := g) (n := n) (X := X))
  exact ⟨fun _ _ => exact_cls,⟨zeroCycle g n X,(inferInstance : IsEmpty _root_.Empty)⟩,
    unions,group_of_adds h⟩

theorem component_grow {k : ℕ} {i : A.M → B.M} (c : Component A B i) (hk : CanAdd g k) :
    Component (growCycle A hk) (growCycle B hk) i := by
  obtain ⟨hi,d,q,r,h⟩ := c
  refine ⟨hi,congrArg (·+k) d,congrArg (·+k) q,congrArg (·+k) r,fun x => ⟨?_,(h x).2.1,?_⟩⟩
  · exact (congrArg (fun v => Fin.append v (0 : V k)) (h x).1).trans (append_resize d _ _)
  · have e := grow_carries (resizeL d) (resizeL q) (h x).2.2 hk
    rw [extResize,extResize] at e
    exact e

theorem component_widen {k : ℕ} {i : A.M → B.M} (c : Component A B i) (hk : Room g k) :
    Component (widen A hk) (widen B hk) i := by
  obtain ⟨hi,d,q,r,h⟩ := c
  exact ⟨hi,d,congrArg (·+k) q,r,fun x => ⟨(h x).1,(h x).2.1,
    change_carries (h x).2.2 (widening _ hk) (widening _ hk)
      (resize (congrArg (·+k) q)) (fun v => append_resize q v (0 : V k))⟩⟩

theorem Split.cofinal (s : Split A B C) :
    ∀ᶠ k in atTop, ∃ P Q R, Upgrade A P k ∧ Upgrade B Q k ∧ Upgrade C R k ∧ Split P Q R := by
  obtain ⟨i,j,hi,hj,b⟩ := s
  filter_upwards [eventually_ge_atTop C.q] with m hm
  obtain ⟨k,l,h,t,hr,hq⟩ := large C hm
  let up := fun Z : Cycle g n X => widen (growCycle Z h) t
  have step (Z : Cycle g n X) (r : Z.r = C.r) (q : Z.q = C.q) : Upgrade Z (up Z) m :=
    ⟨(congrArg (·+k) r).trans hr,(congrArg (fun n => n+k+l) q).trans hq,
      _,grows _ h,widens _ t⟩
  obtain ⟨_,q,r,_⟩ := hi.2
  obtain ⟨_,q',r',_⟩ := hj.2
  exact ⟨_,_,_,step A r q,step B r' q',step C rfl rfl,i,j,
    component_widen (component_grow hi h) t,component_widen (component_grow hj h) t,b⟩

def DirectUnion (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ {A B C D E F : Cycle g n X}, Split A B C → Split D E F →
    Direct A D → Direct B E → Bordant C F

theorem compatible_of_direct (h : DirectUnion g n X) : UnionCompatible g n X := by
  intro A B C D E F s t p q
  obtain ⟨k,⟨P,Q,R,a,b,c,l⟩,⟨S,T,U,d,e,f,r⟩,u,v⟩ :=
    (s.cofinal.and (t.cofinal.and ((bordant_common glue realize stages p).and
      (bordant_common glue realize stages q)))).exists
  exact (ends c.stable.some f.stable.some).mpr (h l r (u _ _ a d) (v _ _ b e))

/- Build a disjoint union of traces whose spatial images are disjoint. Adapted charts keep the boundary faces in a common half-space model. -/
namespace JoinTrace
open GEO12 TraceGlue Collars SmoothManifolds.AtlasData Topology Set
variable {M N : Manifold} (a : M.dim = n+1) (b : N.dim = n+1)

def patches (M N : Manifold) (n : ℕ) : Set (ModelChart (n+1) .halfSpace (M ⊕ N)) :=
  {e | Adapted M Sum.inl (range Sum.inl) e ∨ Adapted N Sum.inr (range Sum.inr) e}

include a b in
theorem compatible : IsContDiffAtlas ⊤ (patches M N n) := by
  apply atlas_of_extends
  · rintro (x|y)
    · obtain ⟨e,h,hx,_⟩ := side_exists a (IsOpenEmbedding.inl (Y := N.carrier)).isEmbedding
        IsOpenEmbedding.inl.isOpen_range Subset.rfl x (mem_range_self _)
      exact ⟨e,.inl h,hx⟩
    · obtain ⟨e,h,hx,_⟩ := side_exists b (IsOpenEmbedding.inr (X := M.carrier)).isEmbedding
        IsOpenEmbedding.inr.isOpen_range Subset.rfl y (mem_range_self _)
      exact ⟨e,.inr h,hx⟩
  rintro e (he|he) f (hf|hf) z hx hy
  · exact same_side IsOpenEmbedding.inl.isEmbedding IsOpenEmbedding.inl.isOpen_range Subset.rfl he hf hx hy
  · obtain ⟨x,rfl⟩ := he.1 hx
    obtain ⟨_,h⟩ := hf.1 hy
    cases h
  · obtain ⟨x,rfl⟩ := he.1 hx
    obtain ⟨_,h⟩ := hf.1 hy
    cases h
  · exact same_side IsOpenEmbedding.inr.isEmbedding IsOpenEmbedding.inr.isOpen_range Subset.rfl he hf hx hy

abbrev space := fromAtlas (lastModel n) (lastModel_val n) _ (compatible a b)

structure Side (M W : Manifold) (i : M → W) : Prop where
  emb : Embedding M W i
  boundary : ∀ x, i x ∈ W.model.boundary W ↔ x ∈ M.model.boundary M
  smooth : ∀ {d} (f : W → V d), Embedded M (f ∘ i) →
    ∀ x, ContMDiffAt W.model 𝓘(ℝ,V d) ∞ f (i x)

include a in
theorem side {D : Type} [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
    {S : Set (ModelChart (n+1) .halfSpace D)} (hs : IsContDiffAtlas ⊤ S)
    {i : M → D} (hi : IsOpenEmbedding i)
    (mem : ∀ e, Adapted M i (range i) e → e ∈ S) :
    Side M (fromAtlas (lastModel n) (lastModel_val n) S hs) i := by
  let W := fromAtlas (lastModel n) (lastModel_val n) S hs
  let j : M → W := i
  have aux (x : M) := side_exists a hi.isEmbedding hi.isOpen_range Subset.rfl x (mem_range_self _)
  have reg (x : M) : ContMDiffAt M.model W.model ∞ j x ∧
      Function.Injective (mfderiv M.model W.model j x) := by
    obtain ⟨e,h,hx,_⟩ := aux x
    exact chart_side (W := W) (i := j) hi.isEmbedding (mem e h) hx (h.2 x hx).1 (h.2 x hx).2
  refine ⟨⟨⟨fun x => (reg x).1,fun x => (reg x).2⟩,hi.isEmbedding⟩,?_,?_⟩
  · intro x
    obtain ⟨e,h,hx,he⟩ := aux x
    exact (boundary_eq W (j x)).symm.trans
      ((fromAtlas_boundary _ _ S hs (mem e h) hx).trans he.symm)
  · intro d f hf x
    obtain ⟨e,h,hx,_⟩ := aux x
    exact side_smooth (W := W) (i := j) hi.isEmbedding (hi.map_nhds_eq x)
      (mem e h) hx (h.2 x hx).1 hf

theorem left : Side M (space a b) Sum.inl :=
  side a (compatible a b) IsOpenEmbedding.inl (fun _ h => .inl h)

theorem right : Side N (space a b) Sum.inr :=
  side b (compatible a b) IsOpenEmbedding.inr (fun _ h => .inr h)

theorem regular [CompactSpace M] [CompactSpace N] {d q r : ℕ}
    {P : M → Datum g r d q} {Q : N → Datum g r d q} {F : space a b → V d}
    (hu : Embedded M (F ∘ Sum.inl)) (hv : Embedded N (F ∘ Sum.inr))
    (hp : ∀ x, NormalAt M (F ∘ Sum.inl) x (P x))
    (hq : ∀ y, NormalAt N (F ∘ Sum.inr) y (Q y))
    (dis : ∀ (x : M) (y : N), F (.inl x) ≠ F (.inr y)) :
    Embedded (space a b) F ∧
    ∀ z, NormalAt (space a b) F z (Sum.elim P Q z) := by
  let W := space a b
  have hs : ContMDiff W.model 𝓘(ℝ,V d) ∞ F := by
    rintro (x|y)
    · exact (left a b).smooth F hu x
    · exact (right a b).smooth F hv y
  have he : Function.Injective F := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (hu.2.1.injective e)
    · exact (dis x y e).elim
    · exact (dis y x e.symm).elim
    · exact congrArg Sum.inr (hv.2.1.injective e)
  have aux : ∀ z : W, Function.Injective (mfderiv W.model 𝓘(ℝ,V d) F z) ∧
      NormalAt W F z (Sum.elim P Q z) := by
    rintro (x|y)
    · exact sideRegular (left a b).emb a (f := F) hs hu x (hp x)
    · exact sideRegular (right a b).emb b (f := F) hs hv y (hq y)
  have : CompactSpace W := (inferInstance : CompactSpace (M ⊕ N))
  exact ⟨⟨hs,(hs.continuous.isClosedEmbedding he).isEmbedding,fun z => (aux z).1⟩,fun z => (aux z).2⟩

variable {U L R : Trace g n X}

def Piece (U R : Trace g n X) (i : U.W → R.W) :=
  ∃ d : U.d = R.d, ∃ q : U.q = R.q, ∀ w,
    R.height (i w) = U.height w ∧ R.space (i w) = resize d (U.space w) ∧
    R.label (i w) = U.label w ∧
    Carries (U.data w) (R.data (i w)) (resize (congrArg (·+1) d)) (resize q)

def Joined (U L R : Trace g n X) :=
  ∃ i j, Piece U R i ∧ Piece L R j ∧ Function.Surjective (Sum.elim i j)

theorem join (U L : Trace g n X) (hr : U.r = L.r) (hq : U.q = L.q)
    (hd : U.d = L.d) (dis : ∀ w z, resize hd (U.space w) ≠ L.space z) :
    ∃ R, Joined U L R := by
  rcases U with ⟨M,u,c,l,r,d,q,s,f,h,k,v,t,ht,bd,e,P,hp,rp⟩
  rcases L with ⟨N,w,c',l',r',d',q',_,_,_,_,v',t',ht',bd',e',Q,hp',rq⟩
  change r = r' at hr
  change d = d' at hd
  change q = q' at hq
  subst r' d' q'
  let F : space u w → V (d+1) := fun x => Fin.snoc (Sum.elim v v' x) (Sum.elim t t' x)
  have sep (x : M) (y : N) : F (.inl x) ≠ F (.inr y) := by
    intro eq
    apply dis x y
    have h := congrArg (fun z : V (d+1) => Fin.init z) eq
    change v x = v' y
    simpa only [F,Sum.elim_inl,Sum.elim_inr,Fin.init_snoc] using h
  have reg := regular u w (F := F) e e' hp hp' sep
  let R : Trace g n X := {
    W := space u w
    dim := rfl
    compact := (inferInstance : CompactSpace (M ⊕ N))
    label := ⟨Sum.elim l l',l.continuous.sumElim l'.continuous⟩
    r := r
    d := d
    q := q
    size := s
    fits := f
    unitaryStage := h
    framedStage := k
    space := Sum.elim v v'
    height := Sum.elim t t'
    interval := by rintro (x|y); exact ht x; exact ht' y
    boundary := by
      rintro (x|y)
      · exact ((left u w).boundary x).trans (bd x)
      · exact ((right u w).boundary y).trans (bd' y)
    embedded := reg.1
    data := Sum.elim P Q
    normal := reg.2
    regular := Join.sum_family (M := M) (N := N) rp rq }
  refine ⟨R,Sum.inl,Sum.inr,⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl,DeformationTrace.carries_id _⟩⟩,
    ⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl,DeformationTrace.carries_id _⟩⟩,?_⟩
  rintro (x|y)
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr y,rfl⟩

theorem carry_back {d e q p r s : ℕ} {a : Datum g r d q} {b : Datum g s e p}
    {hd : d = e} {hq : q = p} (h : Carries a b (resize hd) (resize hq)) :
    Carries b a (resize hd.symm) (resize hq.symm) := by
  have hr := h.1
  subst e p s
  let u := (Module.finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  obtain ⟨v,hv,k⟩ := carries_basis h u
  exact fromBasis v u LinearMap.id LinearMap.id rfl hv.symm
    (fun j => (k j).1.symm) (fun j => (k j).2.symm)

theorem carry_face {d e l m q p t k r s u v : ℕ}
    {a : Datum g r d q} {b : Datum g s e p}
    {c : Datum g u (l+1) t} {z : Datum g v (m+1) k}
    {hd : d = e} {hq : q = p} {he : e = l} {hp : p = t} {hl : l = m} {ht : t = k}
    (h : Carries a b (resize hd) (resize hq))
    (j : Carries b c (fun x => Fin.snoc (resize he x) 0) (resize hp))
    (i : Carries c z (resize (congrArg (·+1) hl)) (resize ht)) :
    Carries a z (fun x => Fin.snoc (resize (hd.trans (he.trans hl)) x) 0)
      (resize (hq.trans (hp.trans ht))) := by
  subst e l m p t k
  exact Stages.compose h (Stages.compose j i)

theorem face_eq {d e l m : ℕ} {hd : d = e} {he : d = l} {hl : l = m}
    (hm : e = m) {x : V d} {y : V e} {z : V l} {w : V m}
    (a : y = resize hd x) (b : z = resize he x) (c : w = resize hl z) :
    w = resize hm y := by subst e l m; exact c.trans (b.trans a.symm)

theorem face {z : ℝ} {i : A.M → C.M} {j : U.W → R.W} (p : Component A C i)
    (q : Piece U R j) (h : Collar U A z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∃ d : C.d = R.d, ∃ t : C.q = R.q, C.r = R.r ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, |s-z| < ε →
      (∀ w, R.height (j w) = s → ∃ x, R.space (j w) = resize d (C.emb (i x))) ∧
      ∀ x, ∃ w, R.height w = s ∧ R.space w = resize d (C.emb (i x)) ∧
        R.label w = C.label (i x) ∧
        Carries (C.data (i x)) (R.data w) (fun v => Fin.snoc (resize d v) 0) (resize t) := by
  obtain ⟨_,d,t,_,a⟩ := p
  obtain ⟨l,k,b⟩ := q
  obtain ⟨ε,hε,hε',e,u,_,c⟩ := h
  have hd := d.symm.trans (e.trans l)
  refine ⟨ε,hε,hε',hd,t.symm.trans (u.trans k),?_,?_⟩
  · have h := C.size.symm.trans (hd.trans R.size)
    exact Nat.add_left_cancel h
  intro s hs hz
  obtain ⟨f,g⟩ := c s hs hz
  constructor
  · intro w hw
    obtain ⟨x,hx⟩ := f w ((b w).1.symm.trans hw)
    exact ⟨x,face_eq hd (a x).1 hx (b w).2.1⟩
  · intro x
    obtain ⟨w,hw,hx,hl,hc⟩ := g x
    exact ⟨j w,(b w).1.trans hw,face_eq hd (a x).1 hx (b w).2.1,
      (b w).2.2.1.trans (hl.trans (a x).2.1.symm),
      carry_face (hl := l) (carry_back (a x).2.2) hc (b w).2.2.2⟩

theorem collar {z : ℝ} (h : Joined U L R) (s : Split A B C) (a : Collar U A z)
    (b : Collar L B z) : Collar R C z := by
  obtain ⟨i,j,p,q,k⟩ := h
  obtain ⟨u,v,l,r,e⟩ := s
  obtain ⟨ε,t,m,d,g,f,H⟩ := face l p a
  obtain ⟨δ,t',_,_,_,_,K⟩ := face r q b
  refine ⟨min ε δ,lt_min t t',lt_of_le_of_lt (min_le_left _ _) m,d,g,f,?_⟩
  intro y hy hz
  obtain ⟨a₁,a₂⟩ := H y hy (lt_min_iff.mp hz).1
  obtain ⟨b₁,b₂⟩ := K y hy (lt_min_iff.mp hz).2
  constructor
  · intro w
    obtain ⟨(x|x),rfl⟩ := k w
    · intro h
      obtain ⟨z,hz⟩ := a₁ x h
      exact ⟨u z,hz⟩
    · intro h
      obtain ⟨z,hz⟩ := b₁ x h
      exact ⟨v z,hz⟩
  · intro x
    obtain ⟨(z|z),rfl⟩ := e.2 x
    · exact a₂ z
    · exact b₂ z

theorem direct {D E F : Cycle g n X} (s : Split A B C) (t : Split D E F)
    (a : Collar U A 0) (b : Collar L B 0) (c : Collar U D 1) (d : Collar L E 1)
    (hd : U.d = L.d) (dis : ∀ w z, resize hd (U.space w) ≠ L.space z) : Direct C F := by
  have ⟨_,_,_,_,q,_,_⟩ := show Collar U A 0 from a
  have ⟨_,_,_,_,q',_,_⟩ := show Collar L B 0 from b
  have ⟨_,_,⟨_,_,j,_,_⟩,⟨_,_,k,_,_⟩,_⟩ := s
  obtain ⟨R,h⟩ := join U L (Nat.add_left_cancel (U.size.symm.trans (hd.trans L.size)))
    (q.symm.trans (j.trans (k.symm.trans q'))) hd dis
  exact ⟨R,collar h s a b,collar h t c d⟩

end JoinTrace
/- Two new normal coordinates suffice for every structure group. Slide the second summand one unit in the last of these coordinates. -/
namespace Separate
open GEO12 Topology Set
abbrev twoAdd (g : StructureGroup) : CanAdd g 2 := fun _ => two

def ConstantNear {Z : Type} [TopologicalSpace Z] (f : Z → ℝ) :=
  ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem tags (s : Split A B C) :
    ∃ (f : C.M → ℝ) (i : A.M → C.M) (j : B.M → C.M),
      ConstantNear f ∧ Component A C i ∧ Component B C j ∧ Function.Bijective (Sum.elim i j) ∧
        (∀ x, f (i x) = 0) ∧ (∀ x, f (j x) = 1) := by
  classical
  obtain ⟨i,j,a,b,h⟩ := s
  have : CompactSpace A.M := A.closed.1
  have : CompactSpace B.M := B.closed.1
  let f := fun z => if z ∈ range i then (0 : ℝ) else 1
  have l (x) : f (i x) = 0 := ite_eq_left (mem_range_self x)
  have ne (x y) : i x ≠ j y := by
    intro e
    cases h.1 (a₁ := .inl x) (a₂ := .inr y) e
  have r (y) : f (j y) = 1 := ite_eq_right (by rintro ⟨x,e⟩; exact ne x y e)
  refine ⟨f,i,j,?_,a,b,h,l,r⟩
  intro z
  obtain ⟨(x|x),rfl⟩ := h.2 z
  · have hx : i x ∈ (range j)ᶜ := by rintro ⟨y,e⟩; exact ne x y e.symm
    filter_upwards [(isCompact_range b.1.2.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
    obtain ⟨(w|w),rfl⟩ := h.2 y
    · exact (l w).trans (l x).symm
    · exact (hy (mem_range_self w)).elim
  · have hx : j x ∈ (range i)ᶜ := by rintro ⟨y,e⟩; exact ne y x e
    filter_upwards [(isCompact_range a.1.2.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (ite_eq_right hy : f y = 1).trans (r x).symm

def path (A : Cycle g n X) (f : A.M → ℝ) (p : ℝ × A.M) :=
  position (A.emb p.2) (p.1*f p.2)

theorem smooth (A : Cycle g n X) {f : A.M → ℝ} (hf : ConstantNear f) :
    ContMDiff (𝓘(ℝ).prod A.M.model) 𝓘(ℝ,V (A.d+2)) ∞ (path A f) := by
  have h : ContMDiff A.M.model 𝓘(ℝ) ∞ f := fun x =>
    (contMDiffAt_const (c := f x)).congr_of_eventuallyEq (hf x)
  apply contMDiff_pi_module_iff.mpr
  intro i
  unfold path position
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (contMDiff_pi_module_iff.mp A.embedded.1 i).comp contMDiff_snd
  | right i =>
    simp only [Fin.append_right]
    fin_cases i
    · exact contMDiff_const
    · exact contMDiff_fst.mul (h.comp contMDiff_snd)

theorem slice (A : Cycle g n X) {f : A.M → ℝ} (hf : ConstantNear f) (t : ℝ) :
    Embedded A.M (fun x => path A f (t,x)) ∧
    ∀ x, NormalAt A.M (fun y => path A f (t,y)) x ((growCycle A (twoAdd g)).data x) := by
  let P := growCycle A (twoAdd g)
  let F := fun x => path A f (t,x)
  have : CompactSpace A.M := A.closed.1
  have hs : ContMDiff A.M.model 𝓘(ℝ,V (A.d+2)) ∞ F :=
    (smooth A hf).comp (contMDiff_const.prodMk contMDiff_id)
  have hi : Function.Injective F :=
    fun _ _ e => A.embedded.2.1.injective (pos_inj e).1
  have he (x : A.M) : mfderiv A.M.model 𝓘(ℝ,V (A.d+2)) F x =
      mfderiv A.M.model 𝓘(ℝ,V (A.d+2)) P.emb x := by
    let c := position (0 : V A.d) (t*f x)
    have eq : F =ᶠ[𝓝 x] fun y => LinearEquiv.refl ℝ (V (A.d+2)) (P.emb y) + c := by
      filter_upwards [hf x] with y hy
      change position (A.emb y) (t*f y) = _
      rw [hy]
      exact pos_eq _ _
    rw [eq.mfderiv_eq]
    exact ContinuousLinearMap.ext ((affine_embedding P.embedded (.refl ℝ _) c).2 x)
  refine ⟨⟨hs,(hs.continuous.isClosedEmbedding hi).isEmbedding,fun x => ?_⟩,fun x v => ?_⟩
  · rw [he x]
    exact P.embedded.2.2 x
  · rw [he x]
    exact P.normal x v

abbrev moved (A : Cycle g n X) {f : A.M → ℝ} (hf : ConstantNear f) : Cycle g n X :=
  { growCycle A (twoAdd g) with
    emb := fun x => path A f (1,x)
    embedded := (slice A hf 1).1
    normal := (slice A hf 1).2 }

theorem moved_stable (A : Cycle g n X) {f : A.M → ℝ} (hf : ConstantNear f) :
    Stable A (moved A hf) := by
  refine ⟨.compose (.add (grows A (twoAdd g))) (.deform { stationary (growCycle A (twoAdd g)) with
    path := path A f
    smooth := (smooth A hf).contMDiffOn
    slices := fun t => (slice A hf t.val).1
    normal := fun t => (slice A hf t.val).2
    start := fun x => ⟨?_,rfl⟩
    finish := fun _ => ⟨rfl,DeformationTrace.carries_id _⟩ })⟩
  change position (A.emb x) (0*f x) = Fin.append (A.emb x) (0 : V 2)
  rw [zero_mul]
  exact congrArg (Fin.append (A.emb x)) (show ![(0:ℝ),0] = (0 : V 2) by funext i; fin_cases i <;> rfl)

abbrev tagged (A : Cycle g n X) (z : ℝ) :=
  moved A (f := fun _ => z) (fun _ => Eventually.of_forall fun _ => rfl)

theorem moved_component {i : A.M → C.M} (h : Component A C i)
    {f : C.M → ℝ} (hf : ConstantNear f) {z : ℝ} (he : ∀ x, f (i x) = z) :
    Component (tagged A z) (moved C hf) i := by
  obtain ⟨e,_,_,_,a⟩ := component_grow h (twoAdd g)
  obtain ⟨_,d,q,r,b⟩ := h
  refine ⟨e,congrArg (·+2) d,congrArg (·+2) q,congrArg (·+2) r,fun x => ⟨?_,(a x).2⟩⟩
  change position (C.emb (i x)) (1*f (i x)) = resize (congrArg (·+2) d) (position (A.emb x) (1*z))
  rw [he,(b x).1]
  exact append_resize d _ _

theorem split_tags (s : Split A B C) :
    ∃ Z, Stable C Z ∧ Split (tagged A 0) (tagged B 1) Z := by
  obtain ⟨f,i,j,hf,a,b,h,l,r⟩ := tags s
  exact ⟨_,moved_stable C hf,i,j,moved_component a hf l,moved_component b hf r,h⟩

def traceEmb (U : Trace g n X) (z : ℝ) (w : U.W) : V (U.d+2+1) :=
  Fin.snoc (position (U.space w) z) (U.height w)

theorem trace_reg (U : Trace g n X) (z : ℝ) :
    Embedded U.W (traceEmb U z) ∧
    ∀ w, NormalAt U.W (traceEmb U z) w ((growTrace U (twoAdd g)).data w) := by
  let T := growTrace U (twoAdd g)
  let c : V (U.d+2+1) := Fin.snoc (position (0 : V U.d) z) 0
  let G := fun w => (Fin.snoc (T.space w) (T.height w) : V (U.d+2+1))
  let L := LinearEquiv.refl ℝ (V (U.d+2+1))
  have : CompactSpace T.W := T.compact
  have eq : traceEmb U z = fun w => L (G w) + c := by
    funext w i
    change (Fin.snoc (position (U.space w) z) (U.height w) : V (U.d+2+1)) i =
      G w i + c i
    cases i using Fin.lastCases with
    | last => simp only [G,c,Fin.snoc_last,add_zero]; rfl
    | cast j => simp only [G,c,Fin.snoc_castSucc,pos_eq (U.space w) z,Pi.add_apply]; rfl
  rw [eq]
  obtain ⟨h,e⟩ := affine_embedding T.embedded L c
  refine ⟨h,fun w v => ?_⟩
  rw [T.normal w v]
  exact forall_congr' fun u => iff_of_eq (congrArg
    (fun y : V (U.d+2+1) => (∑ i, v i * y i) = 0) (e w u).symm)

abbrev taggedTrace (U : Trace g n X) (z : ℝ) : Trace g n X :=
  { growTrace U (twoAdd g) with
    space := fun w => position (U.space w) z
    embedded := (trace_reg U z).1
    normal := (trace_reg U z).2 }

theorem tagged_collar {U : Trace g n X} {t : ℝ} (a : Collar U A t) (z : ℝ) :
    Collar (taggedTrace U z) (tagged A z) t := by
  obtain ⟨ε,l,r,d,q,k,h⟩ := a
  refine ⟨ε,l,r,congrArg (·+2) d,congrArg (·+2) q,congrArg (·+2) k,?_⟩
  have eq (w : U.W) (x : A.M) (e : U.space w = resize d (A.emb x)) :
      (taggedTrace U z).space w = resize (congrArg (·+2) d) ((tagged A z).emb x) := by
    change position (U.space w) z = resize _ (position (A.emb x) (1*z))
    rw [one_mul,e]
    exact append_resize d _ _
  intro s hs ht
  obtain ⟨p,b⟩ := h s hs ht
  constructor
  · intro w hw
    obtain ⟨x,hx⟩ := p w hw
    exact ⟨x,eq w x hx⟩
  · intro x
    obtain ⟨w,hw,hx,hl,hc⟩ := b x
    exact ⟨w,hw,eq w x hx,hl,grow_collar_data hc (twoAdd g)⟩

theorem direct_union : DirectUnion g n X := by
  intro A B C D E F s t a b
  obtain ⟨Z,cz,sz⟩ := split_tags s
  obtain ⟨Y,fy,ty⟩ := split_tags t
  obtain ⟨U,h₁,h₂⟩ := a
  obtain ⟨L,h₃,h₄⟩ := b
  have ⟨_,_,_,d,_,_,_⟩ := show Collar U A 0 from h₁
  have ⟨_,_,_,e,_,_,_⟩ := show Collar L B 0 from h₃
  obtain ⟨_,_,⟨_,j,_⟩,⟨_,k,_⟩,_⟩ := s
  have hd := d.symm.trans (j.trans (k.symm.trans e))
  apply (ends cz.some fy.some).mpr
  exact (JoinTrace.direct sz ty (tagged_collar h₁ 0) (tagged_collar h₃ 1)
    (tagged_collar h₂ 0) (tagged_collar h₄ 1) (congrArg (·+2) hd)
      (fun w z => pos_disjoint hd (U.space w) (L.space z))).bordant

end Separate

theorem groupLaw : Result41Spec.groupLaw.{u} :=
  group_of_compatibility (compatible_of_direct Separate.direct_union)

/- Ordered direct sums in the finite Grassmannian model, including the orientation and both maps between local frames. -/
namespace Blocks
open Module IsotopyLift
variable {d e q p r s : ℕ} {S : Submodule ℝ (V d)} {T : Submodule ℝ (V e)}
def both (S : Submodule ℝ (V d)) (T : Submodule ℝ (V e)) :=
  S.comap (first d e) ⊓ T.comap (lastPart d e)

def pair (S : Submodule ℝ (V d)) (T : Submodule ℝ (V e)) :
    (S × T) ≃ₗ[ℝ] both S T where
  toFun x := ⟨Fin.append x.1.val x.2.val, by
    change first d e _ ∈ S ∧ lastPart d e _ ∈ T
    simp [first,lastPart]⟩
  invFun x := (⟨first d e x.val,x.property.1⟩,⟨lastPart d e x.val,x.property.2⟩)
  left_inv x := by ext <;> simp [first,lastPart]
  right_inv x := Subtype.ext (app_parts x.val)
  map_add' x y := by apply Subtype.ext; funext i; cases i using Fin.addCases <;> simp
  map_smul' c x := by apply Subtype.ext; funext i; cases i using Fin.addCases <;> simp

def frame (u : Basis (Fin r) ℝ S) (v : Basis (Fin s) ℝ T) :=
  ((u.prod v).reindex finSumFinEquiv).map (pair S T)

theorem frame_l (u : Basis (Fin r) ℝ S) (v : Basis (Fin s) ℝ T) (i : Fin r) :
    (frame u v (Fin.castAdd s i)).val = Fin.append (u i).val (0 : V e) := by
  simp [frame,pair]

theorem frame_r (u : Basis (Fin r) ℝ S) (v : Basis (Fin s) ℝ T) (i : Fin s) :
    (frame u v (Fin.natAdd r i)).val = Fin.append (0 : V d) (v i).val := by
  simp [frame,pair]

theorem det (u u' : Basis (Fin r) ℝ S) (v v' : Basis (Fin s) ℝ T) :
    ((frame u v).toMatrix (frame u' v')).det =
      (u.toMatrix u').det * (v.toMatrix v').det := by
  have hm : (frame u v).toMatrix (frame u' v') =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (u.toMatrix u') 0 0 (v.toMatrix v')) := by
    unfold frame
    rw [matrix_map]
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [Basis.toMatrix_apply,Matrix.reindex_apply]
  rw [hm,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]

theorem complex (u : complexPlane S) (v : complexPlane T) : complexPlane (both S T) := by
  refine ⟨u.1.add v.1,fun x hx y h => ⟨?_,?_⟩⟩
  · exact u.2 _ hx.1 (first d e y) (fun i j a b => h (Fin.castAdd e i) (Fin.castAdd e j) a b)
  · exact v.2 _ hx.2 (lastPart d e y) (fun i j a b => h (Fin.natAdd d i) (Fin.natAdd d j)
      (u.1.add a) (by simp [b,Nat.add_assoc]))

abbrev iso (a : Datum g r d q) (b : Datum g s e p) :=
  (pair a.normal b.normal).symm.trans
    ((a.iso.prodCongr b.iso).trans (pair a.plane.space b.plane.space))

theorem iso_pair (a : Datum g r d q) (b : Datum g s e p) (x : a.normal) (y : b.normal) :
    iso a b (pair a.normal b.normal (x,y)) = pair _ _ (a.iso x,b.iso y) := by
  simp [iso]

abbrev reference (a : Datum g r d q) :=
  (finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm

abbrev sum (a : Datum g r d q) (b : Datum g s e p) : Datum g (r+s) (d+e) (q+p) :=
  ⟨both a.normal b.normal,grass g (both a.plane.space b.plane.space)
    ((frame (reference a) (reference b)).map (iso a b))
    (orient a (reference a) * orient b (reference b))
    (fun h => by
      unfold orient
      rw [abs_mul,(a.plane.oriented h _ ((reference a).map a.iso)).1,(b.plane.oriented h _ ((reference b).map b.iso)).1,one_mul])
    (fun h => ⟨(a.plane.unitary h).1.add (b.plane.unitary h).1,
      complex (a.plane.unitary h).2 (b.plane.unitary h).2⟩)
    (fun h => ⟨congrArg₂ (·+·) (a.plane.standard h).1 (b.plane.standard h).1,
      by simp [both,(a.plane.standard h).2,(b.plane.standard h).2]⟩),iso a b⟩

theorem sign_change (h : g = .SO) (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal) :
    orient a u = sgn ((reference a).toMatrix u).det * orient a (reference a) := by
  unfold orient
  rw [(a.plane.oriented h ((reference a).map a.iso) (u.map a.iso)).2,matrix_map]; rfl

theorem sign (a : Datum g r d q) (b : Datum g s e p)
    (u : Basis (Fin r) ℝ a.normal) (v : Basis (Fin s) ℝ b.normal) :
    orient (sum a b) (frame u v) = orient a u * orient b v := by
  classical
  by_cases h : g = .SO
  · rw [sign_change h a u,sign_change h b v]
    change (if g = .SO then sgn (((frame (reference a) (reference b)).map (iso a b)).toMatrix
      ((frame u v).map (iso a b))).det * _ else 1) = _
    rw [ite_eq_left h,matrix_map,det,sgn_mul (dn _ _) (dn _ _)]
    ring
  · unfold orient
    rw [Grass.unsigned _ h,Grass.unsigned _ h,Grass.unsigned _ h,mul_one]

theorem ordered_sum (a : Datum g r d q) (b : Datum g s e p) :
    OrderedSum a b (sum a b) rfl rfl := by
  refine ⟨rfl,fun x y => ⟨pair _ _ (x,y),rfl,congrArg Subtype.val (iso_pair a b x y)⟩,
    fun u v => ⟨frame u v,sign a b u v,rfl,?_⟩⟩
  intro i
  simp only [resize,Fin.cast_refl,Function.comp_id,id_eq]
  cases i using Fin.addCases
  · rw [Fin.append_left,frame_l]
  · rw [Fin.append_right,frame_r]

theorem iso_frame (a : Datum g r d q) (b : Datum g s e p)
    (u : Basis (Fin r) ℝ a.normal) (v : Basis (Fin s) ℝ b.normal) :
    (frame u v).map (iso a b) = frame (u.map a.iso) (v.map b.iso) := by
  ext i : 1
  simp only [frame,Basis.map_apply,Basis.reindex_apply,iso,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  apply congrArg (pair _ _)
  cases finSumFinEquiv.symm i <;> ext <;> simp

variable {D : Type} [TopologicalSpace D]
theorem frame_cont {P : D → Submodule ℝ (V d)} {Q : D → Submodule ℝ (V e)}
    (u : ∀ x, Basis (Fin r) ℝ (P x)) (v : ∀ x, Basis (Fin s) ℝ (Q x))
    (h : ∀ i, Continuous (fun x => (u x i).val)) (k : ∀ i, Continuous (fun x => (v x i).val))
    (i : Fin (r+s)) : Continuous (fun x => (frame (u x) (v x) i).val) := by
  cases i using Fin.addCases with
  | left j => simp only [frame_l]; exact append_cont (h j) continuous_const
  | right j => simp only [frame_r]; exact append_cont continuous_const (k j)

theorem family {P : D → Datum g r d q} {Q : D → Datum g s e p} (h : Family P) (k : Family Q) :
    Family (fun x => sum (P x) (Q x)) := by
  intro x
  obtain ⟨U,hu,hx,u,cu,iu,su⟩ := h x
  obtain ⟨W,hw,hy,v,cv,iv,sv⟩ := k x
  let i : (U ∩ W : Set D) → U := fun z => ⟨z.val,z.property.1⟩
  let j : (U ∩ W : Set D) → W := fun z => ⟨z.val,z.property.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let l := fun z => u (i z)
  let t := fun z => v (j z)
  refine ⟨_,hu.inter hw,⟨hx,hy⟩,fun z => frame (l z) (t z),
    frame_cont l t (fun a => (cu a).comp hi) (fun b => (cv b).comp hj),?_,?_⟩
  · intro a
    have eq (z : (U ∩ W : Set D)) :
        (sum (P z.val) (Q z.val)).iso (frame (l z) (t z) a) =
          frame ((l z).map (P z.val).iso) ((t z).map (Q z.val).iso) a :=
      congrArg (fun w => w a) (iso_frame (P z.val) (Q z.val) (l z) (t z))
    simp_rw [eq]
    exact frame_cont (fun z => (l z).map (P z.val).iso) (fun z => (t z).map (Q z.val).iso)
      (fun a => (iu a).comp hi) (fun b => (iv b).comp hj) a
  · intro z
    exact (sign (P z.val) (Q z.val) (l z) (t z)).trans
      ((congrArg₂ (·*·) (su (i z)) (sv (j z))).trans
        (sign (P x) (Q x) (u ⟨x,hx⟩) (v ⟨x,hy⟩)).symm)

def append (d e : ℕ) : (V d × V e) ≃ₗ[ℝ] V (d+e) where
  toFun x := Fin.append x.1 x.2
  invFun x := (first d e x,lastPart d e x)
  left_inv _ := by ext <;> simp [first,lastPart]
  right_inv := app_parts
  map_add' _ _ := by funext i; cases i using Fin.addCases <;> simp
  map_smul' _ _ := by funext i; cases i using Fin.addCases <;> simp

end Blocks
/- Use a closed first factor and allow a boundary in the second. The last coordinate of the product then detects the boundary. -/
namespace Rectangle
open SmoothManifolds (ModelKind)
open GEO12 SmoothManifolds.AtlasData Topology Collars Set
def kind : ℕ → ModelKind → ModelKind
  | 0, _ => .euclidean
  | _+1, k => k

def model (m : ℕ) : (n : ℕ) → (k : ModelKind) →
    ModelWithCorners ℝ (V (m+n)) (ModelSpace (m+n) (kind n k))
  | 0, _ => flatModel m
  | n+1, .euclidean => flatModel (m+(n+1))
  | n+1, .halfSpace => lastModel (m+n)

theorem inclusion (m n : ℕ) (k : ModelKind) (v : ModelSpace (m+n) (kind n k)) :
    model m n k v = v.val := by cases n <;> cases k <;> rfl

theorem mem_iff (m n : ℕ) (k : ModelKind) (v : V (m+n)) :
    v ∈ modelSet (m+n) (kind n k) ↔ lastPart m n v ∈ modelSet n k := by
  cases n with
  | zero => cases k <;> exact Iff.rfl
  | succ n =>
    cases k with
    | euclidean => exact Iff.rfl
    | halfSpace =>
      change 0 ≤ v (Fin.last (m+n)) ↔ 0 ≤ v (Fin.natAdd m (Fin.last n))
      rfl

def flatten (m n : ℕ) (k : ModelKind) :
    (V m × ModelSpace n k) ≃ₜ ModelSpace (m+n) (kind n k) where
  toFun z := ⟨Fin.append z.1 z.2.val,(mem_iff _ _ _ _).mpr (by
    simpa only [lastPart,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using z.2.property)⟩
  invFun z := (IsotopyLift.first m n z.val,⟨lastPart m n z.val,(mem_iff _ _ _ _).mp z.property⟩)
  left_inv z := by ext <;> simp [IsotopyLift.first,lastPart]
  right_inv z := Subtype.ext (app_parts z.val)
  continuous_toFun := (IsotopyLift.append_cont continuous_fst
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun :=
    ((IsotopyLift.first m n).continuous_of_finiteDimensional.comp continuous_subtype_val).prodMk
      (((lastPart m n).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

variable {M N : Manifold} (h : Closed M)
abbrev mdl (M N : Manifold) := M.model.prod N.model
abbrev patch (N : Manifold) (x : M × N) :=
  ((fullChart h x.1).prod (chartAt (ModelSpace N.dim N.kind) x.2)).trans
    (flatten M.dim N.dim N.kind).toOpenPartialHomeomorph

theorem coord (x y : M × N) : (patch h N x y).val =
    Blocks.append M.dim N.dim (extChartAt (mdl M N) x y) := by
  unfold mdl
  rw [extChartAt_prod]
  change Fin.append (extChartAt M.model x.1 y.1)
    (chartAt (ModelSpace N.dim N.kind) x.2 y.2).val =
    Fin.append (extChartAt M.model x.1 y.1) (extChartAt N.model x.2 y.2)
  rw [ext_value x.2]

theorem src (x y : M × N) : y ∈ (patch h N x).source ↔
    y.1 ∈ (extChartAt M.model x.1).source ∧ y.2 ∈ (extChartAt N.model x.2).source := by
  rw [extChartAt_source N.model]
  exact ⟨fun a => a.1,fun a => ⟨a,trivial⟩⟩

theorem self_mem (x : M × N) : x ∈ (patch h N x).source :=
  (src h x x).mpr ⟨mem_extChartAt_source _,mem_extChartAt_source _⟩

theorem compatible (N : Manifold) : IsContDiffAtlas ⊤ (range (patch h N)) := by
  apply atlas_of_extends
  · exact fun x => ⟨_,⟨x,rfl⟩,self_mem h x⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ z hx hy
  obtain ⟨a,b⟩ := (src h x z).mp hx
  obtain ⟨c,d⟩ := (src h y z).mp hy
  obtain ⟨U,hu,hm,f,hf,ef⟩ := TraceGlue.usual_change M _ _ _ a c
  obtain ⟨W,hw,hn,g,hg,eg⟩ := TraceGlue.usual_change N _ _ _ b d
  let L := (Blocks.append M.dim N.dim).toContinuousLinearEquiv
  have he (p q : M × N) : (patch h N p q).val =
      L (extChartAt M.model p.1 q.1,extChartAt N.model p.2 q.2) := by
    rw [coord,mdl,extChartAt_prod]; rfl
  refine ⟨L.symm ⁻¹' (U ×ˢ W),(hu.prod hw).preimage L.symm.continuous,?_,
    L ∘ Prod.map f g ∘ L.symm,
    L.contDiff.comp_contDiffOn ((hf.prodMap hg).comp L.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)),?_⟩
  · rw [mem_preimage,he,L.symm_apply_apply]
    exact ⟨hm,hn⟩
  filter_upwards [continuous_fst.continuousAt.eventually ef,continuous_snd.continuousAt.eventually eg]
    with w h₁ h₂
  rw [he,he,Function.comp_apply,Function.comp_apply,L.symm_apply_apply]
  exact congrArg L (Prod.ext h₁ h₂)

abbrev space (N : Manifold) : Manifold :=
  fromAtlas (model M.dim N.dim N.kind) (inclusion _ _ _) _ (compatible h N)

def equiv (N : Manifold) : (M × N) ≃ space h N := Equiv.refl _

theorem smooth (N : Manifold) : ContMDiff (mdl M N) (space h N).model ∞ (equiv h N) := by
  intro x
  let L := (Blocks.append M.dim N.dim).toContinuousLinearEquiv
  obtain ⟨hs,hi⟩ := regular_reparam (I := mdl M N) (x := x) L.contDiff L.symm.contDiff L.left_inv
  have hc : ContinuousAt (equiv h N) x := continuousAt_id
  exact (chart_criterion (X := M × N) (I := mdl M N) (space h N) (f := equiv h N) (x := x) hc
    (e := (show Chart (space h N) from patch h N x)) ⟨x,rfl⟩ (self_mem h x) hs (Eventually.of_forall (coord h x)) hi).1

theorem inv_smooth (N : Manifold) :
    ContMDiff (space h N).model (mdl M N) ∞ (equiv h N).symm := by
  intro z
  let W := space h N
  let i := equiv h N
  let x := i.symm z
  let L := (Blocks.append M.dim N.dim).toContinuousLinearEquiv
  let e : Chart W := patch h N x
  have he : e ∈ IsManifold.maximalAtlas W.model ∞ W.carrier :=
    IsManifold.subset_maximalAtlas (show e ∈ atlas (ModelSpace W.dim W.kind) W.carrier from ⟨x,rfl⟩)
  have hs : ContMDiffAt W.model 𝓘(ℝ,V W.dim) ∞ (e.extend W.model) z :=
    e.contMDiffAt_extend he (self_mem h x)
  let c := extChartAt (mdl M N) x
  have hc : ContMDiffAt W.model 𝓘(ℝ,V M.dim × V N.dim) ∞ (c ∘ i.symm) z := by
    apply ((L.symm.contDiff.contMDiff _).comp z hs).congr_of_eventuallyEq
    refine Eventually.of_forall fun y => ?_
    change c (i.symm y) = L.symm (W.model (e y))
    exact (L.symm_apply_apply _).symm.trans (congrArg L.symm ((coord h x (i.symm y)).symm.trans (W.inclusion (e y)).symm))
  have hn : i.symm ⁻¹' c.source ∈ 𝓝 z :=
    (show Continuous i.symm from continuous_id).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := mdl M N) x)
  apply (((contMDiffWithinAt_extChartAt_symm_target_self x).comp z hc.contMDiffWithinAt
    (show MapsTo (c ∘ i.symm) (i.symm ⁻¹' c.source) c.target from fun _ hy => c.map_source hy)).contMDiffAt hn).congr_of_eventuallyEq
  exact Eventually.mono hn fun _ hy => (c.left_inv hy).symm

def diffeo (N : Manifold) : (M × N) ≃ₘ^∞⟮mdl M N,(space h N).model⟯ (space h N) :=
  ⟨equiv h N,smooth h N,inv_smooth h N⟩

theorem boundary (N : Manifold) :
    (space h N).model.boundary (space h N) =
      (diffeo h N).symm ⁻¹' (univ ×ˢ N.model.boundary N) := by
  have : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty h.2
  have eq := (diffeo h N).symm.preimage_boundary (by simp)
  unfold mdl at eq
  have hem : Set.prod (∅ : Set M) (univ : Set N) = ∅ := Set.empty_prod
  rw [ModelWithCorners.boundary_prod,h.2,hem,Set.union_empty] at eq
  exact eq.symm

theorem closed (k : Closed N) : Closed (space h N) := by
  have := h.1
  have := k.1
  exact ⟨(inferInstance : CompactSpace (M × N)),by rw [boundary,k.2,Set.prod_empty,Set.preimage_empty]⟩

variable {d e r s q p : ℕ} {u : M → V d} {v : N → V e}

def cat (u : M → V d) (v : N → V e) (x : M × N) := Fin.append (u x.1) (v x.2)

theorem cat_smooth (hu : Embedded M u) (hv : Embedded N v) :
    ContMDiff (mdl M N) 𝓘(ℝ,V (d+e)) ∞ (cat u v) :=
  ((Blocks.append d e).toContinuousLinearEquiv.contDiff.comp_contMDiff
    ((hu.1.comp contMDiff_fst).prodMk_space (hv.1.comp contMDiff_snd)))

theorem cat_deriv (hu : Embedded M u) (hv : Embedded N v) (x : M × N)
    (a : Tangent M x.1) (b : Tangent N x.2) :
    (mfderiv (mdl M N) 𝓘(ℝ,V (d+e)) (cat u v) x (a,b) : V (d+e)) =
      Fin.append (mfderiv M.model 𝓘(ℝ,V d) u x.1 a : V d)
        (mfderiv N.model 𝓘(ℝ,V e) v x.2 b : V e) := by
  let L := (Blocks.append d e).toContinuousLinearEquiv.toContinuousLinearMap
  have sm : ContMDiff (mdl M N) 𝓘(ℝ,V d × V e) ∞ (Prod.map u v) :=
    (hu.1.comp contMDiff_fst).prodMk_space (hv.1.comp contMDiff_snd)
  have he (I : ModelWithCorners ℝ (V d × V e) (V d × V e))
      (hi : I = 𝓘(ℝ,V d).prod 𝓘(ℝ,V e)) :
      (mfderiv (mdl M N) I (Prod.map u v) x (a,b) : V d × V e) =
        (mfderiv M.model 𝓘(ℝ,V d) u x.1 a,mfderiv N.model 𝓘(ℝ,V e) v x.2 b) := by
    subst I
    rw [← chartedSpaceSelf_prod]
    exact DFunLike.congr_fun (mfderiv_prodMap (p := x) (hu.1.mdifferentiable (by simp) x.1)
      (hv.1.mdifferentiable (by simp) x.2)) (a,b)
  change (mfderiv (mdl M N) 𝓘(ℝ,V (d+e)) (L ∘ Prod.map u v) x (a,b) : V (d+e)) = _
  rw [mfderiv_comp _ (L.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    (sm.mdifferentiable (by simp) _),mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  exact congrArg L (he _ modelWithCornersSelf_prod)
theorem cat_inj (hu : Embedded M u) (hv : Embedded N v) : Function.Injective (cat u v) := by
  intro x y e
  have he := (Blocks.append _ _).injective (a₁ := (u x.1,v x.2)) (a₂ := (u y.1,v y.2)) e
  exact Prod.ext (hu.2.1.injective (congrArg Prod.fst he)) (hv.2.1.injective (congrArg Prod.snd he))

theorem cat_imm (hu : Embedded M u) (hv : Embedded N v) (x : M × N) :
    Function.Injective (mfderiv (mdl M N) 𝓘(ℝ,V (d+e)) (cat u v) x) := by
  rintro ⟨a,b⟩ ⟨c,d'⟩ h
  have eq := (cat_deriv hu hv x a b).symm.trans (h.trans (cat_deriv hu hv x c d'))
  have aux {a b : V d} {c f : V e} (he : Fin.append a c = Fin.append b f) : a = b ∧ c = f :=
    Prod.mk.inj ((Blocks.append d e).injective (a₁ := (a,c)) (a₂ := (b,f)) he)
  obtain ⟨ha,hb⟩ := aux eq
  exact Prod.ext (hu.2.2 x.1 ha) (hv.2.2 x.2 hb)

theorem cat_normal (hu : Embedded M u) (hv : Embedded N v) (x : M × N)
    {P : Datum g r d q} {Q : Datum g s e p} (hp : NormalAt M u x.1 P)
    (hq : NormalAt N v x.2 Q) (w : V (d+e)) :
    w ∈ (Blocks.sum P Q).normal ↔ ∀ z : TangentSpace (mdl M N) x,
      ∑ i, w i * (mfderiv (mdl M N) 𝓘(ℝ,V (d+e)) (cat u v) x z : V (d+e)) i = 0 := by
  change (IsotopyLift.first d e w ∈ P.normal ∧ lastPart d e w ∈ Q.normal) ↔ _
  rw [hp,hq]
  have calcSum (a : Tangent M x.1) (b : Tangent N x.2) :
      (∑ i, w i * (mfderiv (mdl M N) 𝓘(ℝ,V (d+e)) (cat u v) x (a,b) : V (d+e)) i) =
      (∑ i, IsotopyLift.first d e w i * (mfderiv M.model 𝓘(ℝ,V d) u x.1 a : V d) i) +
      (∑ i, lastPart d e w i * (mfderiv N.model 𝓘(ℝ,V e) v x.2 b : V e) i) := by
    have aux (y : V d) (z : V e) :
        (∑ i, w i * Fin.append y z i) =
          (∑ i, IsotopyLift.first d e w i * y i) + (∑ i, lastPart d e w i * z i) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right]; rfl
    rw [cat_deriv hu hv]
    exact aux _ _
  constructor
  · rintro ⟨l,r⟩ ⟨a,b⟩
    exact (calcSum a b).trans ((congrArg₂ (·+·) (l a) (r b)).trans (add_zero _))
  · intro h
    constructor
    · intro a
      have hz : (∑ i, lastPart d e w i * (mfderiv N.model 𝓘(ℝ,V e) v x.2 0 : V e) i) = 0 :=
        Finset.sum_eq_zero fun i _ => (congrArg (lastPart d e w i * ·)
          (congrFun (show (mfderiv N.model 𝓘(ℝ,V e) v x.2 0 : V e) = 0 from map_zero _) i)).trans (mul_zero _)
      exact (add_zero _).symm.trans ((congrArg (_ + ·) hz.symm).trans
        ((calcSum a 0).symm.trans (h (a,0))))
    · intro b
      have hz : (∑ i, IsotopyLift.first d e w i * (mfderiv M.model 𝓘(ℝ,V d) u x.1 0 : V d) i) = 0 :=
        Finset.sum_eq_zero fun i _ => (congrArg (IsotopyLift.first d e w i * ·)
          (congrFun (show (mfderiv M.model 𝓘(ℝ,V d) u x.1 0 : V d) = 0 from map_zero _) i)).trans (mul_zero _)
      exact (zero_add _).symm.trans ((congrArg (· + _) hz.symm).trans
        ((calcSum 0 b).symm.trans (h (0,b))))

theorem regular {W : Manifold} [CompactSpace W] (i : W ≃ₘ^∞⟮W.model,mdl M N⟯ (M × N))
    (hu : Embedded M u) (hv : Embedded N v) :
    Embedded W (cat u v ∘ i) := by
  have h := (cat_smooth hu hv).comp i.contMDiff
  refine ⟨h,(h.continuous.isClosedEmbedding ((cat_inj hu hv).comp i.injective)).isEmbedding,?_⟩
  intro x
  rw [mfderiv_comp x ((cat_smooth hu hv).mdifferentiable (by simp) _) (i.contMDiff.mdifferentiable (by simp) _)]
  exact (cat_imm hu hv _).comp (i.mfderivToContinuousLinearEquiv (by simp) x).injective

theorem normal {W : Manifold} (i : W ≃ₘ^∞⟮W.model,mdl M N⟯ (M × N))
    (hu : Embedded M u) (hv : Embedded N v) (x : W)
    {P : Datum g r d q} {Q : Datum g s e p} (hp : NormalAt M u (i x).1 P)
    (hq : NormalAt N v (i x).2 Q) :
    NormalAt W (cat u v ∘ i) x (Blocks.sum P Q) := by
  intro w
  rw [cat_normal hu hv (i x) hp hq w,
    mfderiv_comp x ((cat_smooth hu hv).mdifferentiable (by simp) _) (i.contMDiff.mdifferentiable (by simp) _)]
  exact (i.mfderivToContinuousLinearEquiv (by simp) x).surjective.forall

abbrev product (A : Cycle g n X) (B : Cycle g m Y) : Cycle g (n+m) (X × Y) :=
  let W := space A.closed B.M
  let i := (diffeo A.closed B.M).symm
  { M := W
    dim := congrArg₂ (·+·) A.dim B.dim
    closed := closed A.closed B.closed
    label := (A.label.prodMap B.label).comp ⟨i,i.continuous⟩
    r := A.r + B.r
    d := A.d + B.d
    q := A.q + B.q
    size := by rw [A.size,B.size]; omega
    fits := Nat.add_le_add A.fits B.fits
    unitaryStage := fun h => ⟨(A.unitaryStage h).1.add (B.unitaryStage h).1,
      (A.unitaryStage h).2.add (B.unitaryStage h).2⟩
    framedStage := fun h => congrArg₂ (·+·) (A.framedStage h) (B.framedStage h)
    emb := cat A.emb B.emb ∘ i
    embedded := by
      have : CompactSpace W := (closed A.closed B.closed).1
      exact regular (W := W) i A.embedded B.embedded
    data := fun x => Blocks.sum (A.data (i x).1) (B.data (i x).2)
    normal := fun x => normal (W := W) i A.embedded B.embedded x (A.normal _) (B.normal _)
    regular := Blocks.family (DeformationTrace.family_comp A.regular i.continuous.fst)
      (DeformationTrace.family_comp B.regular i.continuous.snd) }

theorem product_at (A : Cycle g n X) (B : Cycle g m Y) (a : Even A.r) (b : Even B.r) :
    ProductAt A B (product A B) :=
  ⟨a,b,rfl,rfl,rfl,equiv A.closed B.M,smooth A.closed B.M,inv_smooth A.closed B.M,
    fun x y => ⟨rfl,rfl,Blocks.ordered_sum (A.data x) (B.data y)⟩⟩

end Rectangle

theorem products : HasProducts g n m X Y := by
  intro A B
  obtain ⟨P,h,_,a,_⟩ := evenStages A 0
  obtain ⟨Q,k,_,b,_⟩ := evenStages B 0
  exact ⟨_,_,_,h,k,Rectangle.product_at P Q a b⟩

theorem natural : Result41Spec.natural.{u,v,w,z} := natural_of_products products

namespace Blocks
open Module
variable {d e q p r s t k l : ℕ}

set_option maxHeartbeats 500000 in
theorem order_carries {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t k l}
    {hd : d+e = k} {hq : q+p = l} (o : OrderedSum a b c hd hq) :
    Carries (sum a b) c (resize hd) (resize hq) := by
  subst k l
  obtain ⟨ht,h,f⟩ := o
  subst t
  let u := reference a
  let v := reference b
  obtain ⟨w,hw,_,he⟩ := f u v
  have eq (i) : (w i).val = (frame u v i).val := by
    rw [he]
    simp only [resize,Fin.cast_refl,Function.comp_id,id_eq]
    cases i using Fin.addCases
    · rw [Fin.append_left,frame_l]
    · rw [Fin.append_right,frame_r]
  refine fromBasis (a := sum a b) (b := c) (frame u v) w LinearMap.id LinearMap.id rfl
    (hw.trans (sign a b u v).symm) eq ?_
  intro i
  obtain ⟨⟨x,y⟩,e⟩ := (pair a.normal b.normal).surjective (frame u v i)
  obtain ⟨z,hz,hc⟩ := h x y
  have ez : w i = z := Subtype.ext ((eq i).trans ((congrArg Subtype.val e.symm).trans hz.symm))
  change (c.iso (w i)).val = (iso a b (frame u v i)).val
  rw [ez,← e,iso_pair]
  exact hc

theorem product_unique {A : Cycle g n X} {B : Cycle g m Y} {Z : Cycle g (n+m) (X × Y)}
    (h : ProductAt A B Z) : cls (Rectangle.product A B) = cls Z := by
  obtain ⟨_,_,r,d,q,i,s,t,w⟩ := h
  let P := Rectangle.product A B
  let j := Rectangle.equiv A.closed B.M
  refine cls_stable ⟨.deform { stationary P with
    u := j.symm.trans i
    param := ⟨s.comp (Rectangle.inv_smooth A.closed B.M),
      (Rectangle.smooth A.closed B.M).comp t,fun x => (w (j.symm x).1 (j.symm x).2).2.1⟩
    hd := d
    hq := q
    hr := r.symm
    finish := fun x => ⟨(w (j.symm x).1 (j.symm x).2).1.symm,
      order_carries (w (j.symm x).1 (j.symm x).2).2.2⟩ }⟩

theorem sum_carries {a a' : Datum g r d q} {b b' : Datum g s e p}
    (ha : Carries a a' id id) (hb : Carries b b' id id) :
    Carries (sum a b) (sum a' b') id id := by
  let u := reference a
  let v := reference b
  obtain ⟨u',h,e⟩ := carries_basis ha u
  obtain ⟨v',k,f⟩ := carries_basis hb v
  refine fromBasis (frame u v) (frame u' v') LinearMap.id LinearMap.id rfl ?_ ?_ ?_
  · rw [sign,sign,h,k]
  · intro i
    change (frame u' v' i).val = (frame u v i).val
    cases i using Fin.addCases with
    | left j => rw [frame_l,frame_l]; exact congrArg (fun x => Fin.append x (0 : V _)) (e j).1
    | right j => rw [frame_r,frame_r]; exact congrArg (Fin.append (0 : V _)) (f j).1
  · intro i
    change (((frame u' v').map (iso a' b')) i).val = (((frame u v).map (iso a b)) i).val
    rw [iso_frame,iso_frame]
    cases i using Fin.addCases with
    | left j => rw [frame_l,frame_l]; exact congrArg (fun x => Fin.append x (0 : V _)) (e j).2
    | right j => rw [frame_r,frame_r]; exact congrArg (Fin.append (0 : V _)) (f j).2

theorem sum_resize {a : Datum g r d q} {b : Datum g s e p}
    {r' d' q' s' e' p' : ℕ} {a' : Datum g r' d' q'} {b' : Datum g s' e' p'}
    {hd : d = d'} {hq : q = q'} {he : e = e'} {hp : p = p'}
    (ha : Carries a a' (resize hd) (resize hq)) (hb : Carries b b' (resize he) (resize hp)) :
    Carries (sum a b) (sum a' b') (resize (congrArg₂ (·+·) hd he)) (resize (congrArg₂ (·+·) hq hp)) := by
  have hr := ha.1
  have hs := hb.1
  subst r' s' d' e' q' p'
  exact sum_carries ha hb
end Blocks
namespace Rectangle
variable {D E F : Cycle g m Y}

theorem app_resize {d e k l : ℕ} (hd : d = e) (hk : k = l) (x : V d) (y : V k) :
    Fin.append (resize hd x) (resize hk y) = resize (congrArg₂ (·+·) hd hk) (Fin.append x y) := by
  subst e l; rfl

theorem comp_product {i : A.M → B.M} {j : D.M → E.M} (a : Component A B i) (b : Component D E j) :
    Component (product A D) (product B E) (Prod.map i j) := by
  obtain ⟨hi,d,q,r,h⟩ := a
  obtain ⟨hj,e,p,s,k⟩ := b
  have sm : ContMDiff (mdl A.M D.M) (mdl B.M E.M) ∞ (Prod.map i j) :=
    (hi.1.1.comp contMDiff_fst).prodMk (hj.1.1.comp contMDiff_snd)
  refine component_of ((smooth B.closed E.M).comp (sm.comp (inv_smooth A.closed D.M)))
    (congrArg₂ (·+·) d e) (congrArg₂ (·+·) q p) (congrArg₂ (·+·) r s) ?_
  rintro ⟨x,y⟩
  exact ⟨(congrArg₂ (fun v w => Fin.append v w) (h x).1 (k y).1).trans (app_resize d e _ _),
    congrArg₂ Prod.mk (h x).2.1 (k y).2.1,Blocks.sum_resize (h x).2.2 (k y).2.2⟩

theorem comp_id (A : Cycle g n X) : Component A A id :=
  ⟨⟨⟨contMDiff_id,fun x => by rw [mfderiv_id]; exact Function.injective_id⟩,
    Topology.IsEmbedding.id⟩,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,DeformationTrace.carries_id _⟩⟩

theorem distribute_left (h : Split A B C) (D : Cycle g m Y) :
    Split (product A D) (product B D) (product C D) := by
  obtain ⟨i,j,l,r,b⟩ := h
  refine ⟨_,_,comp_product l (comp_id D),comp_product r (comp_id D),?_⟩
  have eq : Sum.elim (Prod.map i (@id D.M)) (Prod.map j id) =
      Prod.map (Sum.elim i j) id ∘ (Equiv.sumProdDistrib A.M B.M D.M).symm := by
    funext x; cases x <;> rfl
  apply (congrArg Function.Bijective eq).mpr
  exact (b.prodMap Function.bijective_id).comp (Equiv.sumProdDistrib _ _ _).symm.bijective

theorem distribute_right (A : Cycle g n X) (h : Split D E F) :
    Split (product A D) (product A E) (product A F) := by
  obtain ⟨i,j,l,r,b⟩ := h
  refine ⟨_,_,comp_product (comp_id A) l,comp_product (comp_id A) r,?_⟩
  have eq : Sum.elim (Prod.map (@id A.M) i) (Prod.map id j) =
      Prod.map id (Sum.elim i j) ∘ (Equiv.prodSumDistrib A.M D.M E.M).symm := by
    funext x; cases x <;> rfl
  apply (congrArg Function.Bijective eq).mpr
  exact (Function.bijective_id.prodMap b).comp (Equiv.prodSumDistrib _ _ _).symm.bijective

theorem even_pair (A B : Cycle g n X) :
    ∃ P Q R, cls A = cls P ∧ cls B = cls Q ∧ Even P.r ∧ Even Q.r ∧ Even R.r ∧ Split P Q R := by
  obtain ⟨C,U,V,u,v,h⟩ := unions A B
  obtain ⟨k,⟨P,Q,R,p,q,r,s⟩⟩ := Split.cofinal h |>.exists
  exact ⟨P,Q,R,cls_stable (stableEquivalence.trans u p.stable),
    cls_stable (stableEquivalence.trans v q.stable),p.1.symm ▸ even_two_mul k,
    q.1.symm ▸ even_two_mul k,r.1.symm ▸ even_two_mul k,s⟩

def Compatible (g : StructureGroup) (n m : ℕ) (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  ∀ {A B : Cycle g n X} {D E : Cycle g m Y}, Even A.r → Even B.r → Even D.r → Even E.r →
    Bordant A B → Bordant D E → Bordant (product A D) (product B E)

theorem rep {n : ℕ} {T : Type*} [TopologicalSpace T] (x : Classes g n T) :
      ∃ P : Cycle g n T, cls P = x ∧ Even P.r := by
    induction x using Quot.inductionOn with | _ A =>
    obtain ⟨P,h,_,a,_⟩ := evenStages A 0
    exact ⟨P,(cls_stable ⟨.add h⟩).symm,a⟩

theorem descent (h : Compatible g n m X Y) :
    ∃ c : Classes g n X → Classes g m Y → Classes g (n+m) (X × Y),
    ∀ (A : Cycle g n X) (B : Cycle g m Y), Even A.r → Even B.r →
      c (cls A) (cls B) = cls (product A B) := by
  choose P hp ep using fun x : Classes g n X => rep x
  choose Q hq eq using fun x : Classes g m Y => rep x
  exact ⟨fun x y => cls (product (P x) (Q y)),fun A B a b =>
    exact_cls.mpr (h (ep _) a (eq _) b (exact_cls.mp (hp _)) (exact_cls.mp (hq _)))⟩

theorem law_of_compatible
    (h : ∀ {g n m} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y],
      Compatible g n m X Y) : Result41Spec.productLaw.{u,v} := by
  intro g n m X Y _ _
  obtain ⟨c,k⟩ := descent (h (g := g) (n := n) (m := m) (X := X) (Y := Y))
  refine ⟨products,c,?_,?_⟩
  · intro A B Z hz
    obtain ⟨P,Q,a,b,o⟩ := hz
    rw [cls_stable (show Stable A P from ⟨.add a⟩),
      cls_stable (show Stable B Q from ⟨.add b⟩),k P Q o.1 o.2.1]
    exact Blocks.product_unique o
  intro a b d ha hb hd
  constructor
  · intro x y t
    induction x using Quot.inductionOn with | _ A =>
    induction y using Quot.inductionOn with | _ B =>
    obtain ⟨P,Q,R,hp,hq,p,q,r,s⟩ := even_pair A B
    obtain ⟨T,ht,e⟩ := rep t
    change c (a (cls A) (cls B)) t = d (c (cls A) t) (c (cls B) t)
    rw [hp,hq,← ht,ha _ _ _ s.union,k R T r e,k P T p e,k Q T q e,
      hd _ _ _ (distribute_left s T).union]
  · intro x y t
    induction y using Quot.inductionOn with | _ A =>
    induction t using Quot.inductionOn with | _ B =>
    obtain ⟨P,Q,R,hp,hq,p,q,r,s⟩ := even_pair A B
    obtain ⟨T,ht,e⟩ := rep x
    change c x (b (cls A) (cls B)) = d (c x (cls A)) (c x (cls B))
    rw [hp,hq,← ht,hb _ _ _ s.union,k T R e r,k T P e p,k T Q e q,
      hd _ _ _ (distribute_right T s).union]

end Rectangle
namespace Blocks
variable {d e q p r s t k l : ℕ}
def parallel (L : V d →ₗ[ℝ] V t) (K : V e →ₗ[ℝ] V k) :=
  (append t k).toLinearMap.comp ((L.prodMap K).comp (append d e).symm.toLinearMap)

theorem par_app (L : V d →ₗ[ℝ] V t) (K : V e →ₗ[ℝ] V k) (v : V d) (w : V e) :
    parallel L K (Fin.append v w) = Fin.append (L v) (K w) := by
  change append t k ((L.prodMap K) ((append d e).symm (append d e (v,w)))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

theorem carry_parallel {a : Datum g r d q} {a' : Datum g r t q} {b : Datum g s e p}
    {b' : Datum g s k p} (L : V d →ₗ[ℝ] V t) (K : V e →ₗ[ℝ] V k)
    (ha : Carries a a' L id) (hb : Carries b b' K id) :
    Carries (sum a b) (sum a' b') (parallel L K) id := by
  let u := reference a
  let v := reference b
  obtain ⟨u',h,e⟩ := carries_basis ha u
  obtain ⟨v',j,f⟩ := carries_basis hb v
  refine fromBasis (a := sum a b) (b := sum a' b') (frame u v) (frame u' v')
    (parallel L K) LinearMap.id rfl ?_ ?_ ?_
  · rw [sign,sign,h,j]
  · intro i
    change (frame u' v' i).val = parallel L K (frame u v i).val
    cases i using Fin.addCases with
    | left i =>
      rw [frame_l,frame_l,par_app,map_zero]
      exact congrArg (fun x => Fin.append x (0 : V _)) (e i).1
    | right i =>
      rw [frame_r,frame_r,par_app,map_zero]
      exact congrArg (Fin.append (0 : V _)) (f i).1
  · intro i
    change (((frame u' v').map (iso a' b')) i).val = (((frame u v).map (iso a b)) i).val
    rw [iso_frame,iso_frame]
    cases i using Fin.addCases with
    | left i => rw [frame_l,frame_l]; exact congrArg (fun x => Fin.append x (0 : V _)) (e i).2
    | right i => rw [frame_r,frame_r]; exact congrArg (Fin.append (0 : V _)) (f i).2

theorem right_face {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t (k+1) l}
    {hd : e = k} {hq : p = l}
    (h : Carries b c (fun v => Fin.snoc (resize hd v) 0) (resize hq)) :
    Carries (sum a b) (sum a c)
      (fun v => Fin.snoc (resize (congrArg (d+·) hd) v) 0) (resize (congrArg (q+·) hq)) := by
  have ht := h.1
  subst t k l
  have he : (parallel (LinearMap.id : V d →ₗ[ℝ] V d) (TraceGlue.liftVec e) : V (d+e) → V (d+(e+1))) =
      fun v => Fin.snoc (α := fun _ : Fin (d+e+1) => ℝ) v 0 := by
    funext v
    obtain ⟨⟨x,y⟩,rfl⟩ := (append d e).surjective v
    change parallel (LinearMap.id : V d →ₗ[ℝ] V d) (TraceGlue.liftVec e) (Fin.append x y) = Fin.snoc (α := fun _ : Fin (d+e+1) => ℝ) (Fin.append x y) 0
    rw [par_app]; exact Fin.append_snoc _ _ _
  have hv := carry_parallel (a := a) LinearMap.id (TraceGlue.liftVec e) (DeformationTrace.carries_id a) h
  rw [he] at hv
  exact hv

abbrev shuffleData (a : Datum g r (d+1) q) (b : Datum g s e p) :=
  DeformationTrace.push (sum a b) ((shuffle d e).submoduleMap (sum a b).normal)

theorem left_face {a : Datum g r d q} {b : Datum g s e p} {c : Datum g t (k+1) l}
    {hd : d = k} {hq : q = l}
    (h : Carries a c (fun v => Fin.snoc (resize hd v) 0) (resize hq)) :
    Carries (sum a b) (shuffleData c b)
      (fun v => Fin.snoc (resize (congrArg (·+e) hd) v) 0) (resize (congrArg (·+p) hq)) := by
  have ht := h.1
  subst t k l
  apply DeformationTrace.push_carries
    (carry_parallel (TraceGlue.liftVec d) LinearMap.id h (DeformationTrace.carries_id b))
  intro v w hw
  rw [LinearEquiv.submoduleMap_apply,hw]
  obtain ⟨⟨x,y⟩,rfl⟩ := (append d e).surjective v
  change shift d e (parallel (TraceGlue.liftVec d) LinearMap.id (Fin.append x y)) = _
  rw [par_app,shift_app]
  change Fin.snoc (α := fun _ : Fin (d+e+1) => ℝ) (Fin.append (Fin.init (Fin.snoc x (0 : ℝ) : V (d+1))) y)
    ((Fin.snoc x (0 : ℝ) : V (d+1)) (Fin.last d)) = _
  rw [Fin.init_snoc,Fin.snoc_last]; rfl

end Blocks
namespace Rectangle
variable {D E : Cycle g m Y}
abbrev full (U : Trace g n X) (w : U.W) : V (U.d+1) := Fin.snoc (U.space w) (U.height w)

theorem compact (A : Cycle g n X) (U : Trace g m Y) : CompactSpace (space A.closed U.W) := by
  have := A.closed.1
  have := U.compact
  exact (inferInstance : CompactSpace (A.M × U.W))

theorem face (A : Cycle g n X) (U : Trace g m Y) (z : space A.closed U.W) :
    z ∈ (space A.closed U.W).model.boundary (space A.closed U.W) ↔
    U.height ((equiv A.closed U.W).symm z).2 = 0 ∨ U.height ((equiv A.closed U.W).symm z).2 = 1 := by
  rw [boundary]
  exact (and_iff_right (Set.mem_univ _)).trans (U.boundary _)

theorem right_reg (A : Cycle g n X) (U : Trace g m Y) :
    let W := space A.closed U.W
    let i := (diffeo A.closed U.W).symm
    let F := fun x : W => (Fin.snoc (Fin.append (A.emb (i x).1) (U.space (i x).2))
      (U.height (i x).2) : V (A.d+U.d+1))
    Embedded W F ∧ ∀ z, NormalAt W F z (Blocks.sum (d := A.d) (e := U.d+1) (A.data (i z).1) (U.data (i z).2)) := by
  intro W i F
  have : CompactSpace W := compact A U
  have eq : F = cat A.emb (full U) ∘ i := funext fun x => (Fin.append_snoc _ _ _).symm
  rw [eq]
  exact ⟨regular (W := W) i A.embedded U.embedded,fun z =>
    normal (W := W) i A.embedded U.embedded z (A.normal _) (U.normal _)⟩

abbrev rightTrace (A : Cycle g n X) (U : Trace g m Y) : Trace g (n+m) (X × Y) :=
  let i := (diffeo A.closed U.W).symm
  { W := space A.closed U.W
    dim := by change A.M.dim + U.W.dim = _; rw [A.dim,U.dim,Nat.add_assoc]
    compact := compact A U
    label := (A.label.prodMap U.label).comp ⟨i,i.continuous⟩
    r := A.r + U.r
    d := A.d + U.d
    q := A.q + U.q
    size := by rw [A.size,U.size]; omega
    fits := Nat.add_le_add A.fits U.fits
    unitaryStage := fun h => ⟨(A.unitaryStage h).1.add (U.unitaryStage h).1,
      (A.unitaryStage h).2.add (U.unitaryStage h).2⟩
    framedStage := fun h => congrArg₂ (·+·) (A.framedStage h) (U.framedStage h)
    space := fun z => Fin.append (A.emb (i z).1) (U.space (i z).2)
    height := fun z => U.height (i z).2
    interval := fun z => U.interval _
    boundary := face A U
    embedded := (right_reg A U).1
    data := fun z => Blocks.sum (d := A.d) (e := U.d+1) (A.data (i z).1) (U.data (i z).2)
    normal := (right_reg A U).2
    regular := Blocks.family (d := A.d) (e := U.d+1) (DeformationTrace.family_comp A.regular i.continuous.fst)
      (DeformationTrace.family_comp U.regular i.continuous.snd) }

theorem right_collar (A : Cycle g n X) {U : Trace g m Y} {t : ℝ} (h : Collar U D t) :
    Collar (rightTrace A U) (product A D) t := by
  obtain ⟨ε,p,q,d,k,r,h⟩ := h
  refine ⟨ε,p,q,congrArg (A.d+·) d,congrArg (A.q+·) k,congrArg (A.r+·) r,?_⟩
  intro s hs ht
  obtain ⟨a,b⟩ := h s hs ht
  have eq (x : A.M) (w : U.W) (y : D.M) (hw : U.space w = resize d (D.emb y)) :
      Fin.append (A.emb x) (U.space w) = resize (congrArg (A.d+·) d)
        (Fin.append (A.emb x) (D.emb y)) := by
    rw [hw]; exact app_resize rfl d (A.emb x) _
  constructor
  · rintro ⟨x,w⟩ hw
    obtain ⟨y,e⟩ := a w hw
    exact ⟨(x,y),eq x w y e⟩
  · rintro ⟨x,y⟩
    obtain ⟨w,h1,h2,h3,h4⟩ := b y
    exact ⟨(x,w),h1,eq x w y h2,congrArg (Prod.mk (A.label x)) h3,
      Blocks.right_face (a := A.data x) h4⟩

theorem right_direct (A : Cycle g n X) (h : Direct D E) :
    Direct (product A D) (product A E) := by
  obtain ⟨U,h,k⟩ := h
  exact ⟨_,right_collar A h,right_collar A k⟩
def leftSwap (U : Trace g n X) (D : Cycle g m Y) :
    (space D.closed U.W) ≃ₘ^∞⟮(space D.closed U.W).model,mdl U.W D.M⟯ (U.W × D.M) :=
  (diffeo D.closed U.W).symm.trans (Diffeomorph.prodComm _ _ _ _ _)

theorem left_reg (U : Trace g n X) (D : Cycle g m Y) :
    let W := space D.closed U.W
    let i := leftSwap U D
    let F := fun x : W => (Fin.snoc (Fin.append (U.space (i x).1) (D.emb (i x).2))
      (U.height (i x).1) : V (U.d+D.d+1))
    Embedded W F ∧ ∀ z, NormalAt W F z (Blocks.shuffleData (U.data (i z).1) (D.data (i z).2)) := by
  intro W i F
  have : CompactSpace W := compact D U
  have eq : F = shuffle U.d D.d ∘ (cat (full U) D.emb ∘ i) := by
    funext z
    change _ = shift U.d D.d (Fin.append (full U (i z).1) (D.emb (i z).2))
    rw [shift_app]
    simp only [full,Fin.init_snoc,Fin.snoc_last]; rfl
  rw [eq]
  have e := shuffle_emb (g := g) (r := U.r+D.r) (q := U.q+D.q)
    (regular (W := W) i U.embedded D.embedded)
  exact ⟨e.1,fun z => e.2 z _ (normal (W := W) i U.embedded D.embedded z (U.normal _) (D.normal _))⟩

abbrev leftTrace (U : Trace g n X) (D : Cycle g m Y) : Trace g (n+m) (X × Y) :=
  let i := leftSwap U D
  { W := space D.closed U.W
    dim := by change D.M.dim + U.W.dim = _; rw [D.dim,U.dim]; omega
    compact := compact D U
    label := (U.label.prodMap D.label).comp ⟨i,i.continuous⟩
    r := U.r + D.r
    d := U.d + D.d
    q := U.q + D.q
    size := by rw [U.size,D.size]; omega
    fits := Nat.add_le_add U.fits D.fits
    unitaryStage := fun h => ⟨(U.unitaryStage h).1.add (D.unitaryStage h).1,
      (U.unitaryStage h).2.add (D.unitaryStage h).2⟩
    framedStage := fun h => congrArg₂ (·+·) (U.framedStage h) (D.framedStage h)
    space := fun z => Fin.append (U.space (i z).1) (D.emb (i z).2)
    height := fun z => U.height (i z).1
    interval := fun z => U.interval _
    boundary := face D U
    embedded := (left_reg U D).1
    data := fun z => Blocks.shuffleData (U.data (i z).1) (D.data (i z).2)
    normal := (left_reg U D).2
    regular := DeformationTrace.push_family
      (Blocks.family (DeformationTrace.family_comp U.regular i.continuous.fst)
        (DeformationTrace.family_comp D.regular i.continuous.snd))
      (fun z => (shuffle U.d D.d).submoduleMap (Blocks.sum (U.data (i z).1) (D.data (i z).2)).normal)
      (fun _ _ hv => (shuffle U.d D.d).toContinuousLinearEquiv.continuous.comp hv) }

theorem left_collar (D : Cycle g m Y) {U : Trace g n X} {t : ℝ} (h : Collar U A t) :
    Collar (leftTrace U D) (product A D) t := by
  obtain ⟨ε,p,q,d,k,r,h⟩ := h
  refine ⟨ε,p,q,congrArg (·+D.d) d,congrArg (·+D.q) k,congrArg (·+D.r) r,?_⟩
  intro s hs ht
  obtain ⟨a,b⟩ := h s hs ht
  have eq (x : A.M) (w : U.W) (y : D.M) (hw : U.space w = resize d (A.emb x)) :
      Fin.append (U.space w) (D.emb y) = resize (congrArg (·+D.d) d)
        (Fin.append (A.emb x) (D.emb y)) := by
    rw [hw]; exact append_resize d _ _
  constructor
  · rintro ⟨y,w⟩ hw
    obtain ⟨x,e⟩ := a w hw
    exact ⟨(x,y),eq x w y e⟩
  · rintro ⟨x,y⟩
    obtain ⟨w,h1,h2,h3,h4⟩ := b x
    exact ⟨(y,w),h1,eq x w y h2,congrArg (fun t => (t,D.label y)) h3,
      Blocks.left_face (b := D.data y) h4⟩

theorem left_direct (D : Cycle g m Y) (h : Direct A B) :
    Direct (product A D) (product B D) := by
  obtain ⟨U,h,k⟩ := h
  exact ⟨_,left_collar D h,left_collar D k⟩

end Rectangle
namespace Blocks
open Module
variable {d e f q p l r s t : ℕ}
theorem append_zero (d e : ℕ) : Fin.append (0 : V d) (0 : V e) = 0 := by
  funext i; cases i using Fin.addCases <;> simp

theorem assoc_col {S : Submodule ℝ (V d)} {T : Submodule ℝ (V e)} {U : Submodule ℝ (V f)}
    (a : Basis (Fin r) ℝ S) (b : Basis (Fin s) ℝ T) (c : Basis (Fin t) ℝ U)
    (i : Fin (r+s+t)) :
    (frame (frame a b) c i).val = resize (Nat.add_assoc d e f).symm
      (frame a (frame b c) (Fin.cast (Nat.add_assoc r s t) i)).val := by
  refine Fin.addCases (fun l => ?_) (fun k => ?_) i
  · rw [frame_l]
    refine Fin.addCases (fun ll => ?_) (fun lr => ?_) l
    · simp only [frame_l,Fin.castAdd_castAdd,Fin.cast_cast,Fin.cast_refl,id_eq]
      rw [Fin.append_assoc,append_zero]; rfl
    · simp only [frame_r,Fin.castAdd_natAdd,Fin.cast_cast,Fin.cast_refl,id_eq,frame_l]
      rw [Fin.append_assoc]; rfl
  · simp only [frame_r,← Fin.natAdd_natAdd]
    rw [← append_zero d e,Fin.append_assoc]; rfl

theorem assoc (a : Datum g r d q) (b : Datum g s e p) (c : Datum g t f l) :
    Carries (sum a (sum b c)) (sum (sum a b) c)
      (resize (Nat.add_assoc d e f).symm) (resize (Nat.add_assoc q p l).symm) := by
  let u := reference a
  let v := reference b
  let w := reference c
  refine fromBasis (a := sum a (sum b c)) (b := sum (sum a b) c)
    (frame u (frame v w)) (frame (frame u v) w)
    (resizeL (Nat.add_assoc d e f).symm) (resizeL (Nat.add_assoc q p l).symm)
    (Nat.add_assoc r s t) ?_ (assoc_col u v w) ?_
  · rw [sign,sign,sign,sign,mul_assoc]
  intro i
  change (((frame (frame u v) w).map (iso (sum a b) c)) i).val =
    resize (Nat.add_assoc q p l).symm (((frame u (frame v w)).map (iso a (sum b c))) (Fin.cast (Nat.add_assoc r s t) i)).val
  erw [iso_frame (sum a b) c (frame u v) w,iso_frame a (sum b c) u (frame v w)]
  change (frame ((frame u v).map (iso a b)) (w.map c.iso) i).val =
    resize (Nat.add_assoc q p l).symm (frame (u.map a.iso) ((frame v w).map (iso b c)) (Fin.cast (Nat.add_assoc r s t) i)).val
  rw [iso_frame,iso_frame]
  exact assoc_col _ _ _ _

theorem grow_right {k : ℕ} (a : Datum g r d q) (b : Datum g s e p) (h : CanAdd g k) :
    Carries (sum a (grow b h)) (grow (sum a b) h)
      (resize (Nat.add_assoc d e k).symm) (resize (Nat.add_assoc q p k).symm) := by
  have e₁ := order_carries (grow_order b h)
  have e₂ := order_carries (grow_order (sum a b) h)
  have e₃ := sum_carries (DeformationTrace.carries_id a) (JoinTrace.carry_back e₁)
  exact Stages.compose e₃ (Stages.compose (assoc a b (coords h)) e₂)

theorem widen_right {k : ℕ} (a : Datum g r d q) (b : Datum g s e p) (h : Room g k) :
    Carries (sum a ((widening _ h).change b)) ((widening _ h).change (sum a b))
      id (resize (Nat.add_assoc q p k).symm) := by
  let u := reference a
  let v := reference b
  let b' := (widening p h).change b
  let c := (widening (q+p) h).change (sum a b)
  refine fromBasis (a := sum a b') (b := c) (frame u v) (frame u v)
    LinearMap.id (resizeL (Nat.add_assoc q p k).symm) rfl ?_ (fun _ => rfl) ?_
  · unfold b' c
    rw [Inclusion.orient_eq,sign,sign,Inclusion.orient_eq]
  intro i
  obtain ⟨⟨x,y⟩,he⟩ := (pair a.normal b.normal).surjective (frame u v i)
  change Fin.append (iso a b (frame u v i)).val (0 : V k) =
    resize (Nat.add_assoc q p k).symm (iso a b' (frame u v i)).val
  rw [← he,iso_pair,iso_pair]
  exact Fin.append_assoc (a.iso x).val (b.iso y).val (0 : V k)

theorem inclusion_left {k : ℕ} (a : Datum g r d q) (b : Datum g s e p) (h : Room g k) :
    Carries (sum a b) (sum ((widening _ h).change a) b)
      id (extendL (ins (rfl : q+k=q+k)) p) := by
  let u := reference a
  let v := reference b
  let a' := (widening q h).change a
  refine fromBasis (a := sum a b) (b := sum a' b) (frame u v) (frame u v)
    LinearMap.id _ rfl ?_ (fun _ => rfl) ?_
  · unfold a'
    rw [sign,sign,Inclusion.orient_eq]
  intro i
  obtain ⟨⟨x,y⟩,he⟩ := (pair a.normal b.normal).surjective (frame u v i)
  change (iso a' b (frame u v i)).val = extendL (ins (rfl : q+k=q+k)) p (iso a b (frame u v i)).val
  rw [← he,iso_pair,iso_pair]
  exact (extend_apply (ins (rfl : q+k=q+k)) (a.iso x).val (b.iso y).val).symm
end Blocks

namespace Rectangle
variable {k : ℕ}

theorem grow_right (A : Cycle g n X) (D : Cycle g m Y) (h : CanAdd g k) :
    cls (product A (growCycle D h)) = cls (product A D) := by
  let P := product A (growCycle D h)
  let Q := growCycle (product A D) h
  have s : Stable P Q := by
    refine ⟨.deform { stationary P with
      u := Equiv.refl _
      param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
      hd := (Nat.add_assoc A.d D.d k).symm
      hq := (Nat.add_assoc A.q D.q k).symm
      hr := (Nat.add_assoc A.r D.r k).symm
      finish := ?_ }⟩
    rintro ⟨x,y⟩
    exact ⟨(Fin.append_assoc (A.emb x) (D.emb y) (0 : V k)).symm,
      Blocks.grow_right (A.data x) (D.data y) h⟩
  exact (cls_stable s).trans (cls_stable ⟨.add (grows _ h)⟩).symm

theorem widen_right (A : Cycle g n X) (D : Cycle g m Y) (h : Room g k) :
    cls (product A (widen D h)) = cls (product A D) := by
  let P := product A (widen D h)
  let Q := widen (product A D) h
  have s : Stable P Q := by
    refine ⟨.deform { stationary P with
      u := Equiv.refl _
      param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
      hq := (Nat.add_assoc A.q D.q k).symm
      finish := ?_ }⟩
    rintro ⟨x,y⟩
    exact ⟨rfl,Blocks.widen_right (A.data x) (D.data y) h⟩
  exact (cls_stable s).trans (cls_stable ⟨.includeStage (widens _ h)⟩).symm

theorem widen_left (A : Cycle g n X) (D : Cycle g m Y) (h : Room g k) :
    cls (product (widen A h) D) = cls (product A D) := by
  let H : CanAdd g D.q := fun e => (D.unitaryStage e).2
  let L := cycleBlend A (rfl : A.q+k=A.q+k) h H
  let P := product A D
  let Q := product (widen A h) D
  let R : Cycle g (n+m) (X × Y) :=
    { Q with
      data := fun x => (L 0).change (P.data x)
      normal := P.normal
      regular := Inclusion.family (fun _ => L 0) P.regular
        (fun _ _ hv => (L 0).L.toContinuousLinearMap.continuous.comp hv) }
  have inc : Enlarges P R := by
    refine ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,k,swapSize rfl D.q,rfl,fun x => ⟨rfl,?_⟩⟩
    have hv := (L 0).carries (P.data x)
    have he : (L 0).L = ins (swapSize (rfl : A.q+k=A.q+k) D.q) := blend_zero _ _ _ _
    rw [he] at hv
    exact hv
  have s : Stable R Q := by
    refine ⟨.deform { stationary R with
      u := Equiv.refl _
      param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
      data := fun z => (L z.1.val).change (P.data z.2)
      regular := ?_
      normal := fun _ => P.normal
      start := fun _ => ⟨rfl,rfl⟩
      finish := ?_ }⟩
    · exact Inclusion.family (fun z : Time × P.M => L z.1.val)
        (DeformationTrace.family_comp P.regular continuous_snd)
        (fun _ _ hv => mix_cont rfl (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val)) hv)
    · rintro ⟨x,y⟩
      refine ⟨rfl,change_left (L 1) ?_⟩
      have he : (L 1).L = extendL (ins (rfl : A.q+k=A.q+k)) D.q := blend_one _ _ _ _
      rw [he]
      exact Blocks.inclusion_left (A.data x) (D.data y) h
  exact ((cls_stable ⟨.includeStage inc⟩).trans (cls_stable s)).symm

theorem upgrade_exists (A : Cycle g n X) (z : ℕ) (hz : A.q ≤ z) :
    ∃ k l, ∃ h : CanAdd g k, ∃ t : Room g l, Upgrade A (widen (growCycle A h) t) z := by
  obtain ⟨k,l,h,t,r,q⟩ := large A hz
  exact ⟨k,l,h,t,r,q,_,grows _ h,widens _ t⟩

theorem right_bordant (A : Cycle g n X) {D E : Cycle g m Y} (h : Bordant D E) :
    cls (product A D) = cls (product A E) := by
  obtain ⟨z,t,d,e⟩ := ((bordant_common glue realize stages h).and
    ((Filter.eventually_ge_atTop D.q).and (Filter.eventually_ge_atTop E.q))).exists
  obtain ⟨_,_,u,v,a⟩ := upgrade_exists D z d
  obtain ⟨_,_,w,x,b⟩ := upgrade_exists E z e
  have he := exact_cls.mpr (right_direct A (t _ _ a b)).bordant
  rw [widen_right,grow_right,widen_right,grow_right] at he
  exact he

def EvenGrowth (g : StructureGroup) (n m : ℕ) (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  ∀ (A : Cycle g n X) (D : Cycle g m Y) {k : ℕ} (h : CanAdd g k),
    Even A.r → Even D.r → Even k → cls (product (growCycle A h) D) = cls (product A D)

theorem compatible_of_growth (growth : EvenGrowth g n m X Y) : Compatible g n m X Y := by
  intro A B D E ha hb hd _ h j
  obtain ⟨z,t,d,e⟩ := ((bordant_common glue realize stages h).and
    ((Filter.eventually_ge_atTop A.q).and (Filter.eventually_ge_atTop B.q))).exists
  obtain ⟨k,_,u,v,a⟩ := upgrade_exists A z d
  obtain ⟨l,_,w,x,b⟩ := upgrade_exists B z e
  have hk : Even k := by
    have hz : A.r + k = 2*z := a.1
    rw [Nat.even_iff] at ha ⊢; omega
  have hl : Even l := by
    have hz : B.r + l = 2*z := b.1
    rw [Nat.even_iff] at hb ⊢; omega
  have he := exact_cls.mpr (left_direct D (t _ _ a b)).bordant
  rw [widen_left,widen_left,growth A D u ha hd hk,growth B D w hb hd hl] at he
  exact exact_cls.mp (he.trans (right_bordant B j))

end Rectangle
end IndexGeometry.TOP05.Result41

end

noncomputable section
open IndexGeometry.TOP05.BordismSpec IndexGeometry.TOP05.Result41Spec
namespace IndexGeometry.TOP05.Result41
universe u v
open NormalTransport NormalTransport.Stages
open scoped Manifold ContDiff
variable {g : StructureGroup} {n m : ℕ} {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]
/- An even permutation of coordinates acts by a smooth isotopy. Pair transpositions and interpolate their reflection normals in an open half-space. -/
namespace Motion
open Equiv
variable {d : ℕ}

structure Rotation (d : ℕ) where
  L : ℝ → V d ≃ₗ[ℝ] V d
  orth : ∀ t x y, L t x ⬝ᵥ L t y = x ⬝ᵥ y
  smooth : ContDiff ℝ ∞ (fun z : ℝ × V d => L z.1 z.2)
  start : ∀ x, L 0 x = x

def reflect (u x : V d) := x - (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) • u

theorem orth (u : V d) (h : u ≠ 0) (x y : V d) :
    reflect u x ⬝ᵥ reflect u y = x ⬝ᵥ y := by
  have hu : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp h
  simp only [reflect,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm u y]
  field_simp
  ring

def house (u : V d) (h : u ≠ 0) : V d ≃ₗ[ℝ] V d :=
  let L : V d →ₗ[ℝ] V d := {
    toFun := reflect u
    map_add' := by
      intro x y
      simp only [reflect,add_dotProduct,mul_add,add_div,add_smul]; abel
    map_smul' := by
      intro a x
      simp only [reflect,smul_dotProduct,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
      rw [show 2 * (a * (x ⬝ᵥ u)) / (u ⬝ᵥ u) = a * (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) by ring] }
  LinearEquiv.ofInjectiveEndo L (by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : L x ⬝ᵥ L x = x ⬝ᵥ x := orth u h x x
    rw [hx,zero_dotProduct] at he
    exact dotProduct_self_eq_zero.mp he.symm)

def diff (i j : Fin d) : V d := Pi.single i 1 - Pi.single j 1

theorem transposition (i j : Fin d) (h : i ≠ j) (x : V d) :
    reflect (diff i j) x = x ∘ swap i j := by
  have e : diff i j ⬝ᵥ diff i j = 2 := by
    rw [diff,sub_dotProduct,single_dotProduct,single_dotProduct]
    norm_num [Pi.single_apply,h,h.symm]
  rw [reflect,e,diff,dotProduct_sub,dotProduct_single,dotProduct_single]
  funext k
  by_cases a : k = i
  · subst k; simp [h]
  by_cases b : k = j
  · subst k; simp [h.symm]
  simp [a,b,swap_apply_of_ne_of_ne a b]

theorem refl_smooth {u : ℝ → V d} (hu : ContDiff ℝ ∞ u) (h : ∀ t, u t ≠ 0) :
    ContDiff ℝ ∞ (fun z : ℝ × V d => reflect (u z.1) z.2) := by
  have dot {x y : ℝ × V d → V d} (a : ContDiff ℝ ∞ x) (b : ContDiff ℝ ∞ y) :
      ContDiff ℝ ∞ (fun z => x z ⬝ᵥ y z) := by
    unfold dotProduct
    exact ContDiff.sum fun i _ => ((contDiff_pi.mp a) i).mul ((contDiff_pi.mp b) i)
  have hv := hu.comp (contDiff_fst (F := V d))
  exact contDiff_snd.sub (((contDiff_const.mul (dot contDiff_snd hv)).div (dot hv hv)
    (fun z => mt dotProduct_self_eq_zero.mp (h z.1))).smul hv)

def Realizes (σ : Perm (Fin d)) := ∃ R : Rotation d, ∀ x, R.L 1 x = x ∘ σ

theorem two_swaps (i j k l : Fin d) (h : i ≠ j) (g : k ≠ l) :
    Realizes (swap i j * swap k l) := by
  have ex (a b : Fin d) (n : a ≠ b) :
      ∃ u : V d, 0 < u ⬝ᵥ (fun i => (i.val : ℝ)) ∧ ∀ x, reflect u x = x ∘ swap a b := by
    rcases lt_or_gt_of_ne n with h|h
    · refine ⟨diff b a,?_,by rw [swap_comm a b]; exact transposition _ _ n.symm⟩
      simp only [diff,sub_dotProduct,single_dotProduct,one_mul,sub_pos]
      exact_mod_cast h
    · refine ⟨diff a b,?_,transposition _ _ n⟩
      simp only [diff,sub_dotProduct,single_dotProduct,one_mul,sub_pos]
      exact_mod_cast h
  obtain ⟨a,ha,ea⟩ := ex i j h
  obtain ⟨b,hb,eb⟩ := ex k l g
  let u := fun t : ℝ => (1-t)^2 • a + t^2 • b
  have e : u 0 = a := by simp [u]
  have f : u 1 = b := by simp [u]
  have nz (t) : u t ≠ 0 := by
    have pos : 0 < u t ⬝ᵥ (fun i => (i.val : ℝ)) := by
      simp only [u,add_dotProduct,smul_dotProduct,smul_eq_mul]
      by_cases ht : t = 0
      · simp [ht,ha]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ha.le) (mul_pos (sq_pos_of_ne_zero ht) hb)
    intro he
    rw [he,zero_dotProduct] at pos
    exact lt_irrefl _ pos
  have na : a ≠ 0 := e ▸ nz 0
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  refine ⟨⟨fun t => (house a na).trans (house (u t) (nz t)),?_,?_,?_⟩,?_⟩
  · intro t x y
    exact (orth _ (nz t) _ _).trans (orth _ na _ _)
  · exact (refl_smooth hu nz).comp (contDiff_fst.prodMk
      (refl_smooth contDiff_const (fun _ => na)))
  · intro x
    change reflect (u 0) (reflect a x) = _
    rw [e,ea,ea]
    funext z; simp
  · intro x
    change reflect (u 1) (reflect a x) = _
    rw [f,ea,eb]; rfl

theorem Realizes.mul {σ τ : Perm (Fin d)} (h : Realizes σ) (k : Realizes τ) :
    Realizes (σ * τ) := by
  obtain ⟨R,h⟩ := h
  obtain ⟨S,k⟩ := k
  refine ⟨⟨fun t => (R.L t).trans (S.L t),
    fun t x y => (S.orth t _ _).trans (R.orth t x y),
    S.smooth.comp (contDiff_fst.prodMk R.smooth),?_⟩,?_⟩
  · intro x; simp only [LinearEquiv.trans_apply,S.start,R.start]
  · intro x; simp only [LinearEquiv.trans_apply,h,k]; rfl

theorem even (σ : Perm (Fin d)) (hs : Perm.sign σ = 1) : Realizes σ := by
  suffices (Perm.sign σ = 1 → Realizes σ) ∧
      (Perm.sign σ = -1 → ∀ i j, i ≠ j → Realizes (swap i j * σ)) from this.1 hs
  clear hs
  induction σ using Perm.swap_induction_on with
  | one =>
    refine ⟨fun _ => ⟨⟨fun _ => .refl ℝ _,fun _ _ _ => rfl,contDiff_snd,fun _ => rfl⟩,fun _ => rfl⟩,?_⟩
    simp
  | swap_mul σ x y h ih =>
    rw [map_mul,Perm.sign_swap h,neg_one_mul]
    constructor
    · intro e; exact ih.2 (neg_eq_iff_eq_neg.mp e) _ _ h
    intro e i j hij
    rw [← mul_assoc]
    exact (two_swaps _ _ _ _ hij h).mul (ih.1 (neg_inj.mp e))

variable {e k : ℕ}

theorem rotate_val {n : ℕ} (i : Fin n) (k : ℕ) :
    ((finRotate n ^ k) i).val = (i.val+k)%n := by
  have := i.neZero
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,finRotate_apply,Fin.val_add,ih,Fin.val_one',Nat.mod_add_mod,
      Nat.add_mod_mod,Nat.add_assoc]

def tailPerm (d k e : ℕ) : Perm (Fin (d+(k+e))) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin d)) (finRotate (k+e) ^ k))

def turn (d k e : ℕ) : Perm (Fin (d+k+e)) :=
  (finCongr (Nat.add_assoc d k e).symm).permCongr (tailPerm d k e)

theorem exchange (d k e : ℕ) : d+k+e = d+e+k := by omega

def index (d k e : ℕ) : Fin (d+e+k) ≃ Fin (d+k+e) :=
  (finCongr (exchange d k e).symm).trans (turn d k e)

theorem turn_sign (d e : ℕ) (h : Even k) : Perm.sign (turn d k e) = 1 := by
  rw [turn,Perm.sign_permCongr,tailPerm,Perm.sign_permCongr,Perm.sign_sumCongr,
    Perm.sign_refl,one_mul,map_pow,sign_finRotate,← pow_mul,(h.mul_left _).neg_one_pow]

theorem tail_val (i : Fin (d+e+k)) :
    (index d k e i).val = if i.val < d then i.val else
      d + ((i.val-d+k)%(k+e)) := by
  let j := Fin.cast (show d+e+k = d+(k+e) by omega) i
  change (tailPerm d k e j).val = if j.val < d then j.val else d + ((j.val-d+k)%(k+e))
  generalize j = z
  cases z using Fin.addCases with
  | left x => simp [tailPerm,Equiv.permCongr_apply]
  | right x =>
    simp [tailPerm,Equiv.permCongr_apply,rotate_val,Nat.not_lt.mpr (Nat.le_add_right _ _)]

theorem index₁ (i : Fin d) :
    index d k e ((i.castAdd e).castAdd k) = (i.castAdd k).castAdd e := by
  apply Fin.ext
  rw [tail_val]; simp

theorem index₂ (i : Fin e) :
    index d k e ((Fin.natAdd d i).castAdd k) = Fin.natAdd (d+k) i := by
  apply Fin.ext
  rw [tail_val]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  rw [ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem index₃ (i : Fin k) :
    index d k e (Fin.natAdd (d+e) i) = (Fin.natAdd d i).castAdd e := by
  apply Fin.ext
  rw [tail_val]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  rw [ite_eq_right (by omega),show d+e+i.val-d+k = i.val+(k+e) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def permute (d k e : ℕ) : V (d+k+e) →ₗ[ℝ] V (d+e+k) where
  toFun v := v ∘ index d k e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block (x : V d) (y : V k) (z : V e) :
    permute d k e (Fin.append (Fin.append x y) z) = Fin.append (Fin.append x z) y := by
  funext i
  change Fin.append _ _ (index d k e i) = _
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [index₁]; simp
    · rw [index₂]; simp
  · rw [index₃]; simp

open Module Blocks
variable {r s t q p l : ℕ}

theorem orient_even (a : Datum g r d q) (u : Basis (Fin r) ℝ a.normal)
    (σ : Perm (Fin r)) (h : Perm.sign σ = 1) : orient a (u.reindex σ.symm) = orient a u := by
  by_cases hg : g = .SO
  · have eq : u.toMatrix (u.reindex σ.symm) = (u.toMatrix u).submatrix id σ := by
      ext; simp only [Basis.toMatrix_apply,Basis.reindex_apply,Equiv.symm_symm,
        Matrix.submatrix_apply,id_eq]
    have pos : 0 < (u.toMatrix (u.reindex σ.symm)).det := by
      rw [eq,Matrix.det_permute',h]
      simp
    unfold orient
    rw [(a.plane.oriented hg (u.map a.iso) _).2,IsotopyLift.matrix_map,ite_eq_left pos,one_mul]
  · unfold orient; rw [Grass.unsigned _ hg,Grass.unsigned _ hg]

theorem frame_col {A : Submodule ℝ (V d)} {B : Submodule ℝ (V k)} {C : Submodule ℝ (V e)}
    (u : Basis (Fin r) ℝ A) (v : Basis (Fin s) ℝ B) (w : Basis (Fin t) ℝ C)
    (i : Fin (r+t+s)) :
    (frame (frame u w) v i).val =
      permute d k e (frame (frame u v) w (index r s t i)).val := by
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [index₁,frame_l,frame_l,frame_l,frame_l,block]
    · rw [index₂,frame_l,frame_r,frame_r,← append_zero d k,block]
  · rw [index₃,frame_r,frame_l,frame_r,block,append_zero]

theorem exchange_data (a : Datum g r d q) (b : Datum g s k l) (c : Datum g t e p)
    (hs : Even s) : Carries (sum (sum a b) c) (sum (sum a c) b) (permute d k e) (permute q l p) := by
  let u := reference a
  let v := reference b
  let w := reference c
  let z := frame (frame u v) w
  let σ := turn r s t
  refine fromBasis (a := sum (sum a b) c) (b := sum (sum a c) b)
    (z.reindex σ.symm) (frame (frame u w) v) (permute d k e) (permute q l p)
    (exchange r s t).symm ?_ (fun i => by rw [Basis.reindex_apply]; exact frame_col u v w i) ?_
  · rw [orient_even _ _ _ (turn_sign r t hs)]
    unfold z
    rw [sign,sign,sign,sign,mul_right_comm]
  intro i
  rw [Basis.reindex_apply]
  change (((frame (frame u w) v).map (iso (sum a c) b)) i).val =
    permute q l p (((frame (frame u v) w).map (iso (sum a b) c)) (index r s t i)).val
  erw [iso_frame (sum a c) b (frame u w) v,iso_frame (sum a b) c (frame u v) w]
  change (frame ((frame u w).map (iso a c)) (v.map b.iso) i).val =
    permute q l p (frame ((frame u v).map (iso a b)) (w.map c.iso) (index r s t i)).val
  rw [iso_frame,iso_frame]
  exact frame_col _ _ _ _

theorem grow_data (a : Datum g r d q) (b : Datum g s e p) (h : CanAdd g k) (hk : Even k) :
    Carries (sum (grow a h) b) (grow (sum a b) h) (permute d k e) (permute q k p) := by
  have h₁ := sum_carries (JoinTrace.carry_back (order_carries (grow_order a h)))
    (DeformationTrace.carries_id b)
  have h₂ := order_carries (grow_order (sum a b) h)
  have hx := Stages.compose h₁ (Stages.compose (exchange_data a (coords h) b hk) h₂)
  exact hx

open DeformationTrace (push push_carries push_family family_comp carries_id)
variable {A B : Cycle g n X}

theorem rot_reg (A : Cycle g n X) (R : Rotation A.d) (t : ℝ) :
    Embedded A.M (R.L t ∘ A.emb) ∧
      ∀ x, NormalAt A.M (R.L t ∘ A.emb) x
        (DeformationTrace.push (A.data x) ((R.L t).submoduleMap (A.data x).normal)) := by
  have := A.closed.1
  obtain ⟨h,e⟩ := affine_embedding A.embedded (R.L t) 0
  simp only [add_zero] at h e
  refine ⟨h,fun x v => ?_⟩
  obtain ⟨v,rfl⟩ := (R.L t).surjective v
  have hm : R.L t v ∈ (A.data x).normal.map (R.L t).toLinearMap ↔ v ∈ (A.data x).normal :=
    ⟨fun ⟨w,hw,eq⟩ => (R.L t).injective eq ▸ hw,fun hw => ⟨v,hw,rfl⟩⟩
  refine hm.trans ((A.normal x v).trans (forall_congr' fun u => iff_of_eq ?_))
  have e0 : (fun y => R.L t (A.emb y) + 0) = R.L t ∘ A.emb := funext fun _ => add_zero _
  rw [e0] at e
  exact ((congrArg (fun z : V A.d => (R.L t v ⬝ᵥ z) = 0) (e x u)).trans
    (congrArg (· = 0) (R.orth t v _))).symm

abbrev rotated (A : Cycle g n X) (R : Rotation A.d) (t : ℝ) : Cycle g n X :=
  { A with
    emb := R.L t ∘ A.emb
    embedded := (rot_reg A R t).1
    data := fun x => DeformationTrace.push (A.data x) ((R.L t).submoduleMap (A.data x).normal)
    normal := (rot_reg A R t).2
    regular := push_family A.regular (fun x => (R.L t).submoduleMap (A.data x).normal)
      (fun _ _ h => (R.L t).toContinuousLinearEquiv.continuous.comp h) }

theorem rotate_stable (A : Cycle g n X) (R : Rotation A.d) :
    Stable A (rotated A R 1) := by
  have h : Stable A (rotated A R 0) := by
    refine ⟨.deform { stationary A with
      u := Equiv.refl _
      param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
      finish := fun x => ⟨(R.start _).symm,?_⟩ }⟩
    apply push_carries (carries_id (A.data x))
    intro v w e
    exact (R.start w.val).trans e
  refine stableEquivalence.trans h ⟨.deform {
    u := Equiv.refl _
    param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
    hd := rfl
    hq := rfl
    hr := rfl
    path := fun z => R.L z.1 (A.emb z.2)
    smooth := (R.smooth.comp_contMDiff
      (contMDiff_fst.prodMk_space (A.embedded.1.comp contMDiff_snd))).contMDiffOn
    slices := fun t => (rot_reg A R t.val).1
    data := fun z => (rotated A R z.1.val).data z.2
    regular := ?_
    normal := fun t => (rot_reg A R t.val).2
    start := fun _ => ⟨rfl,rfl⟩
    finish := fun _ => ⟨rfl,carries_id _⟩ }⟩
  exact push_family (family_comp A.regular (continuous_snd (X := Time)))
    (fun z => (R.L z.1.val).submoduleMap (A.data z.2).normal)
    (fun _ _ h => R.smooth.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk h))

theorem link {u : A.M ≃ B.M} (hu : Param A B u) {hd : A.d = B.d} (hr : A.r = B.r)
    (emb : ∀ x, resize hd (A.emb x) = B.emb (u x))
    {k : ℕ} (hq : A.q + k = B.q) (I : ℝ → Inclusion g A.q B.q)
    (cont : Continuous (fun z : ℝ × V A.q => (I z.1).L z.2))
    (start : (I 0).L = ins hq)
    (finish : ∀ x, Carries (A.data x) (B.data (u x)) (resize hd) (I 1).L) : Stable A B := by
  let R : Cycle g n X :=
    { A with
      q := B.q
      fits := hr.symm ▸ B.fits
      unitaryStage := fun e => ⟨(A.unitaryStage e).1,(B.unitaryStage e).2⟩
      framedStage := fun e => (B.framedStage e).trans hr.symm
      data := fun x => (I 0).change (A.data x)
      normal := A.normal
      regular := Inclusion.family (fun _ => I 0) A.regular
        (fun _ _ h => (I 0).L.toContinuousLinearMap.continuous.comp h) }
  have h : Enlarges A R := by
    refine ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,k,hq,rfl,fun x => ⟨rfl,?_⟩⟩
    have e := (I 0).carries (A.data x)
    rw [start] at e
    exact e
  refine ⟨.compose (.includeStage h) (.deform {
    u := u
    param := hu
    hd := hd
    hq := rfl
    hr := hr
    path := fun z => A.emb z.2
    smooth := (A.embedded.1.comp contMDiff_snd).contMDiffOn
    slices := fun _ => A.embedded
    data := fun z => (I z.1.val).change (A.data z.2)
    regular := ?_
    normal := fun _ => A.normal
    start := fun _ => ⟨rfl,rfl⟩
    finish := fun x => ⟨emb x,change_left (I 1) (finish x)⟩ })⟩
  exact Inclusion.family (fun z : Time × A.M => I z.1.val)
    (family_comp A.regular continuous_snd)
    (fun _ _ hv => cont.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk hv))

theorem J_smul (x : V d) (t : ℝ) : J (t • x) = t • J x := by
  simpa using J_comb x x t 0

def bridgeL (h : d = e) (K : V d →ₗ[ℝ] V e) (t : ℝ) : V d →ₗ[ℝ] V (e+e) :=
  (append e e).toLinearMap.comp (((1-t) • resizeL h).prod (t • K))

theorem bridge_inj (h : d = e) (K : V d →ₗ[ℝ] V e) (hi : Function.Injective K) (t : ℝ) :
    Function.Injective (bridgeL h K t) := by
  subst e
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq := (append d d).injective (a₁ := ((1-t) • v,t • K v)) (a₂ := 0)
    (hv.trans (map_zero _).symm)
  by_cases ht : t = 0
  · simpa [ht] using congrArg Prod.fst eq
  apply hi
  rw [map_zero]
  exact (smul_eq_zero.mp (show t • K v = 0 from congrArg Prod.snd eq)).resolve_left ht

def bridge (h : d = e) (K : V d →ₗ[ℝ] V e) (hi : Function.Injective K)
    (hj : ∀ v, J (K v) = K (J v)) (he : Even e) (t : ℝ) : Inclusion .U d (e+e) where
  L := bridgeL h K t
  inj := bridge_inj h K hi t
  unitary _ := by
    apply map_complex _ (he.add he)
    intro v
    change J (Fin.append ((1-t) • resize h v) (t • K v)) =
      Fin.append ((1-t) • resize h (J v)) (t • K (J v))
    rw [Japp he he,J_smul,J_smul,J_resize,hj]
  framed := by intro h; cases h

theorem bridge_cont (h : d = e) (K : V d →ₗ[ℝ] V e) :
    Continuous (fun z : ℝ × V d => bridgeL h K z.1 z.2) :=
  IsotopyLift.append_cont
    ((continuous_const.sub continuous_fst).smul
      ((resizeL h).toContinuousLinearMap.continuous.comp continuous_snd))
    (continuous_fst.smul (K.toContinuousLinearMap.continuous.comp continuous_snd))

theorem bridge_zero (h : d = e) (K : V d →ₗ[ℝ] V e) :
    bridgeL h K 0 = ins (congrArg (·+e) h) := by
  subst e
  apply LinearMap.ext; intro v
  change Fin.append ((1-(0:ℝ)) • v) ((0:ℝ) • K v) = Fin.append v (0 : V d)
  simp

theorem bridge_one (h : d = e) (K : V d →ₗ[ℝ] V e) (v : V d) :
    bridgeL h K 1 v = Fin.append (0 : V e) (K v) := by
  change Fin.append ((1-(1:ℝ)) • resize h v) ((1:ℝ) • K v) = _
  simp

abbrev shiftedTarget (B : Cycle .U n X) :=
  let L := bridge (rfl : B.q=B.q) LinearMap.id Function.injective_id (fun _ => rfl)
    (B.unitaryStage rfl).2 1
  { widen B (k := B.q) ⟨fun _ => (B.unitaryStage rfl).2,by intro h; cases h⟩ with
    data := fun x => L.change (B.data x)
    normal := B.normal
    regular := Inclusion.family (fun _ => L) B.regular
      (fun _ _ h => L.L.toContinuousLinearMap.continuous.comp h) }

theorem to_shift {A B : Cycle .U n X} {u : A.M ≃ B.M} (hu : Param A B u)
    {hd : A.d = B.d} (hr : A.r = B.r) (emb : ∀ x, resize hd (A.emb x) = B.emb (u x))
    (hq : A.q = B.q) (K : V A.q →ₗ[ℝ] V B.q) (hi : Function.Injective K)
    (hj : ∀ v, J (K v) = K (J v))
    (h : ∀ x, Carries (A.data x) (B.data (u x)) (resize hd) K) :
    Stable A (shiftedTarget B) := by
  refine link (u := u) hu hr emb (congrArg (·+B.q) hq)
    (bridge hq K hi hj (B.unitaryStage rfl).2) (bridge_cont hq K) (bridge_zero hq K) ?_
  intro x
  let L := bridge (rfl : B.q=B.q) LinearMap.id Function.injective_id (fun _ => rfl)
    (B.unitaryStage rfl).2 1
  have he : L.L ∘ K = (bridgeL hq K 1 : V A.q → V (B.q+B.q)) := by
    funext v
    exact (bridge_one rfl LinearMap.id (K v)).trans (bridge_one hq K v).symm
  have hc := Stages.compose (h x) (L.carries (B.data (u x)))
  rw [he] at hc
  exact hc

theorem resize_inj {d e : ℕ} (h : d = e) : Function.Injective (resize h) := by
  subst e; exact Function.injective_id

def realMove (hg : g ≠ .U) (h : d = e) (R : Rotation d) (t : ℝ) : Inclusion g d e where
  L := (resizeL h).comp (R.L t).toLinearMap
  inj := (resize_inj h).comp (R.L t).injective
  unitary u := (hg u).elim
  framed _ := h.symm

theorem target {u : A.M ≃ B.M} (hu : Param A B u)
    {hd : A.d = B.d} (hr : A.r = B.r) (emb : ∀ x, resize hd (A.emb x) = B.emb (u x))
    (hq : A.q = B.q) (K : V A.q →ₗ[ℝ] V B.q)
    (P : Rotation A.q) (hp : ∀ v, resize hq (P.L 1 v) = K v)
    (hj : g = .U → ∀ v, J (K v) = K (J v))
    (h : ∀ x, Carries (A.data x) (B.data (u x)) (resize hd) K) : Stable A B := by
  by_cases hg : g = .U
  · subst g
    have inj : Function.Injective K := by
      intro x y e
      exact (P.L 1).injective (resize_inj hq ((hp x).trans (e.trans (hp y).symm)))
    have he : Stable B (shiftedTarget B) :=
      to_shift (u := Equiv.refl _) ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩ rfl
        (hd := rfl) (fun _ => rfl) rfl LinearMap.id Function.injective_id
        (fun _ => rfl) (fun x => carries_id _)
    exact stableEquivalence.trans (to_shift hu hr emb hq K inj (hj rfl) h) (stableEquivalence.symm he)
  refine link hu hr emb (k := 0) hq (realMove hg hq P) ?_ ?_ ?_
  · exact (resizeL hq).toContinuousLinearMap.continuous.comp P.smooth.continuous
  · apply LinearMap.ext
    intro v
    change resize hq (P.L 0 v) = resize hq (Fin.append v (0 : V 0))
    rw [P.start,Fin.append_right_nil _ _ rfl]
    rfl
  · have e : (realMove hg hq P 1).L = K := LinearMap.ext hp
    rw [e]
    exact h

theorem unpush {a : Datum g r d q} {b : Datum g s e p} (L : V d ≃ₗ[ℝ] V d)
    {hd : d = e} (K : V q →ₗ[ℝ] V p)
    (h : Carries a b (resize hd ∘ L) K) :
    Carries (DeformationTrace.push a (L.submoduleMap a.normal)) b (resize hd) K := by
  let u := reference a
  obtain ⟨v,hv,f⟩ := carries_basis h u
  refine fromBasis (a := DeformationTrace.push a (L.submoduleMap a.normal)) (b := b)
    (u.map (L.submoduleMap a.normal)) v (resizeL hd) K h.1.symm ?_ (fun i => (f i).1) ?_
  · exact hv.trans (DeformationTrace.push_orient _ _ _).symm
  · intro i
    rw [Basis.map_apply,DeformationTrace.push_iso]
    exact (f i).2

theorem compare {u : A.M ≃ B.M} (hu : Param A B u)
    {hd : A.d = B.d} (hr : A.r = B.r) (L : V A.d →ₗ[ℝ] V B.d)
    (R : Rotation A.d) (hR : ∀ v, resize hd (R.L 1 v) = L v)
    (emb : ∀ x, L (A.emb x) = B.emb (u x))
    (hq : A.q = B.q) (K : V A.q →ₗ[ℝ] V B.q)
    (P : Rotation A.q) (hp : ∀ v, resize hq (P.L 1 v) = K v)
    (hj : g = .U → ∀ v, J (K v) = K (J v))
    (h : ∀ x, Carries (A.data x) (B.data (u x)) L K) : Stable A B := by
  apply stableEquivalence.trans (rotate_stable A R)
  refine target (u := u) hu (hd := hd) hr (fun x => (hR _).trans (emb x)) hq K P hp hj ?_
  intro x
  apply unpush (R.L 1) K
  rw [show resize hd ∘ (R.L 1) = ⇑L from funext hR]
  exact h x

theorem permute_J (hd : Even d) (hk : Even k) (he : Even e) (v : V (d+k+e)) :
    J (permute d k e v) = permute d k e (J v) := by
  obtain ⟨⟨u,z⟩,rfl⟩ := (append (d+k) e).surjective v
  obtain ⟨⟨x,y⟩,rfl⟩ := (append d k).surjective u
  change J (permute d k e (Fin.append (Fin.append x y) z)) =
    permute d k e (J (Fin.append (Fin.append x y) z))
  rw [block,Japp (hd.add he) hk,Japp hd he,Japp (hd.add hk) he,Japp hd hk,block]

theorem motion (d e : ℕ) (hk : Even k) :
    ∃ R : Rotation (d+k+e), ∀ v, resize (exchange d k e) (R.L 1 v) = permute d k e v := by
  obtain ⟨R,h⟩ := even _ (turn_sign d e hk)
  refine ⟨R,fun v => ?_⟩
  rw [h]
  rfl

/- Move the added normal block through the second ambient and classifying blocks. The corresponding permutation of the ordered normal frame also has positive sign. -/
theorem growth : Rectangle.EvenGrowth g n m X Y := by
  intro A B k h _ _ hk
  let P := Rectangle.product (growCycle A h) B
  let Q := growCycle (Rectangle.product A B) h
  obtain ⟨R,hR⟩ := motion A.d B.d hk
  obtain ⟨S,hS⟩ := motion A.q B.q hk
  have hs : Stable P Q := by
    refine compare (u := Equiv.refl _) ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
      (hd := exchange A.d k B.d) (exchange A.r k B.r) (permute A.d k B.d) R hR ?_
      (exchange A.q k B.q) (permute A.q k B.q) S hS ?_ ?_
    · rintro ⟨x,y⟩
      exact block (A.emb x) (0 : V k) (B.emb y)
    · intro e
      exact permute_J (A.unitaryStage e).2 hk (B.unitaryStage e).2
    · rintro ⟨x,y⟩
      exact grow_data (A.data x) (B.data y) h hk
  exact (cls_stable hs).trans (cls_stable ⟨.add (grows _ h)⟩).symm

end Motion

theorem productLaw : Result41Spec.productLaw.{u,v} :=
  Rectangle.law_of_compatible (Rectangle.compatible_of_growth Motion.growth)

end IndexGeometry.TOP05.Result41
