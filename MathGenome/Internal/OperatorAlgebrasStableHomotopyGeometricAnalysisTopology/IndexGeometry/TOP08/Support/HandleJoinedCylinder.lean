import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleJoinedCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

variable {d k q : ℕ} {A M B : Closed.{0} d}
  {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
  {r s : ℕ} {f : A.X → M.X → Prop} {g : M.X → B.X → Prop}

theorem closedFeet (l : Batch k q L r f) : IsClosed {x | ¬ ∃ y, f x y} := by
  let := A.smooth.topologicalManifold.hausdorff
  obtain ⟨F⟩ := Labels.outerFaces l id
  have eq : {x | ¬ ∃ y, f x y} = ⋃ i, range (F.lower i).a := by
    ext x
    simp only [mem_ofPred_eq, F.domain, not_not]
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => (isCompact_range (F.lower i).emb.continuous).isClosed

/-- The later support pulls back compactly into O. Even its closure
misses the closure of the earlier support under the exterior graph. -/
theorem supports (l : Batch k q L r f) (h : Batch k q R s g)
    (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z))
    {O : Set A.X} (op : IsOpen O)
    (big : {x | ¬ ∃ z y, f x y ∧ g y z} ⊆ O) :
    ∃ (U : Set A.X) (V : Set M.X), IsOpen U ∧ IsOpen V ∧
      {x | ¬ ∃ y, f x y} ⊆ U ∧ {y | ¬ ∃ z, g y z} ⊆ V ∧
      closure U ⊆ O ∧
      (∀ y ∈ closure V, ∃ x ∈ O, f x y) ∧
      ∀ x ∈ closure U, ∀ y ∈ closure V, ¬ f x y := by
  let := A.smooth.topologicalManifold.hausdorff
  let := M.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  let := M.closed.1
  obtain ⟨F⟩ := Labels.outerFaces l id
  obtain ⟨e,he,_⟩ := F.transport
  obtain ⟨rev⟩ := l.reverse
  have no : IsOpen F.newOutside := by
    unfold Labels.OuterFaces.newOutside
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (F.upper i).emb.continuous).isClosed).isOpen_compl
  let D := Subtype.val '' (e '' (Subtype.val ⁻¹' O))
  have od : IsOpen D := no.isOpenMap_subtype_val _
    (e.isOpenMap _ (op.preimage continuous_subtype_val))
  have sub : {y | ¬ ∃ z, g y z} ⊆ D := by
    intro y hy
    obtain ⟨x,hx⟩ := (apart y).resolve_right hy
    have xo : x ∈ O := big (show ¬ ∃ z w, f x w ∧ g w z from by
      rintro ⟨z,w,fw,gw⟩
      exact hy ⟨z,rev.unique fw hx ▸ gw⟩)
    let a : F.oldOutside := ⟨x,(F.domain x).mp ⟨_,hx⟩⟩
    exact ⟨e a,⟨a,xo,rfl⟩,rev.unique (he a) hx⟩
  obtain ⟨V,ov,bv,cv⟩ := normal_exists_closure_subset (closedFeet h) od sub
  have pull : ∀ y ∈ closure V, ∃ x ∈ O, f x y := by
    intro y hy
    obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := cv hy
    exact ⟨_,ha,he a⟩
  choose p po pf using fun y : ↥(closure V) => pull y.val y.property
  let := isCompact_iff_compactSpace.mp (isClosed_closure (s := V)).isCompact
  have cp : Continuous p := (Labels.graphContinuous l p Subtype.val pf).mpr continuous_subtype_val
  have small : {x | ¬ ∃ y, f x y} ⊆ O \ range p := by
    intro x hx
    constructor
    · apply big
      rintro ⟨z,y,hxy,_⟩
      exact hx ⟨y,hxy⟩
    · rintro ⟨y,rfl⟩
      exact hx ⟨_,pf y⟩
  obtain ⟨U,ou,bu,cu⟩ := normal_exists_closure_subset (closedFeet l)
    (op.sdiff (isCompact_range cp).isClosed) small
  refine ⟨U,V,ou,ov,bu,bv,fun _ hx => (cu hx).1,pull,?_⟩
  intro x hx y hy hxy
  exact (cu hx).2 ⟨⟨y,hy⟩,l.unique (pf ⟨y,hy⟩) hxy⟩

variable {W : Body.{0} (d+1)}

theorem child {l : Batch k q L r f} (hl : BatchModel l)
    (E : Place (patches W.smooth.smoothStructure.val) L)
    {U : Set A.X} (o : IsOpen U) (b : {x | ¬ ∃ y, f x y} ⊆ U) :
    Nonempty (Child W l E U) := by
  obtain ⟨T,lo,hi,reg,H,sp,m⟩ := hl W E U o b
  exact ⟨⟨T,lo,hi,reg,H,sp,m⟩⟩

theorem prepare (cut : Cut L R C) (l : Batch k q L r f) (h : Batch k q R s g)
    (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z))
    (hl : BatchModel l) (hr : BatchModel h)
    (E : Place (patches W.smooth.smoothStructure.val) C)
    {O : Set A.X} (op : IsOpen O)
    (big : {x | ¬ ∃ z y, f x y ∧ g y z} ⊆ O) :
    ∃ (U : Set A.X) (V : Set M.X)
      (D : Child W l (E.restrict cut.left) U)
      (G : Child W h (E.restrict cut.right) V),
      IsOpen U ∧ IsOpen V ∧ closure U ⊆ O ∧
      {x | ¬ ∃ y, f x y} ⊆ U ∧ {y | ¬ ∃ z, g y z} ⊆ V ∧
      (∀ y ∈ closure V, ∃ x ∈ O, f x y) ∧
      (∀ x ∈ closure U, ∀ y ∈ closure V, ¬ f x y) ∧
      (∀ y, (¬ ∃ x ∉ closure U, f x y) → y ∉ closure V ∧ ∃ z, g y z) ∧
      D.T.low = E.low ∧ G.T.high = E.high ∧
      D.T.region ∪ G.T.region = range E.e ∧
      D.T.region ∩ G.T.region = D.T.high ∧ D.T.high = G.T.low ∧
      (∀ i z, z ∈ closure (D.H.tube i) →
        D.T.cyl (z,0) ∈ (E.e ∘ C.incoming.map) '' O) ∧
      (∀ i z, z ∈ closure (G.H.tube i) →
        ∃ x ∈ O \ closure U, ∃ y, f x y ∧
          G.T.cyl (z,0) = E.e (cut.i (L.outgoing.map y))) := by
  obtain ⟨U,V,ou,ov,bu,bv,cu,pull,sep⟩ := supports l h apart op big
  obtain ⟨D⟩ := child hl (E.restrict cut.left) ou bu
  obtain ⟨G⟩ := child hr (E.restrict cut.right) ov bv
  have seam (y : M.X) : cut.i (L.outgoing.map y) = cut.j (R.incoming.map y) :=
    (cut.meet _ _).mpr ⟨y,rfl,rfl⟩
  refine ⟨U,V,D,G,ou,ov,cu,bu,bv,pull,sep,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have outside : y ∉ closure V := by
      intro v
      obtain ⟨x,_,xy⟩ := pull y v
      exact hy ⟨x,fun u => sep x u y v xy,xy⟩
    exact ⟨outside,Classical.byContradiction fun a => outside (subset_closure (bv a))⟩
  · rw [D.low]
    exact congrArg (fun a => range (E.e ∘ a)) cut.base
  · rw [G.high]
    exact congrArg (fun a => range (E.e ∘ a)) cut.top
  · rw [D.region,G.region]
    change range (E.e ∘ cut.i) ∪ range (E.e ∘ cut.j) = _
    rw [range_comp,range_comp,← image_union,cut.cover,image_univ]
  · rw [D.region,G.region,D.high]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x,rfl⟩,y,eq⟩
      obtain ⟨z,rfl,rfl⟩ := (cut.meet x y).mp (E.emb.injective eq.symm)
      exact ⟨z,rfl⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨⟨_,rfl⟩,_,congrArg E.e (seam z).symm⟩
  · rw [D.high,G.low]
    exact congrArg (fun a => range (E.e ∘ a)) (funext seam)
  · intro i z hz
    obtain ⟨x,u,eq⟩ := D.support i z hz
    exact ⟨x,cu (subset_closure u),(congrArg E.e (congrFun cut.base x).symm).trans eq⟩
  · intro i z hz
    obtain ⟨y,v,eq⟩ := G.support i z hz
    obtain ⟨x,o,xy⟩ := pull y (subset_closure v)
    exact ⟨x,⟨o,fun u => sep x u y (subset_closure v) xy⟩,y,xy,
      eq.symm.trans (congrArg E.e (seam y).symm)⟩

section
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)
include D G

theorem compositeGraph (x : A.X) (z : B.X) :
    (∃ y, f x y ∧ g y z) ↔
      ∃ a b, a ∉ ⋃ i, range (D.T.foot i) ∧ b ∉ ⋃ i, range (G.T.foot i) ∧
        E.e (C.incoming.map x) = D.T.cyl (a,0) ∧
        D.T.cyl (a,1) = G.T.cyl (b,0) ∧
        E.e (C.outgoing.map z) = G.T.cyl (b,1) := by
  have left := D.marked.2.2.2.2.2.2.1
  have right := G.marked.2.2.2.2.2.2.1
  have seam (y : M.X) : E.e (cut.i (L.outgoing.map y)) = E.e (cut.j (R.incoming.map y)) :=
    congrArg E.e ((cut.meet _ _).mpr ⟨y,rfl,rfl⟩)
  rw [← congrFun cut.base x,← congrFun cut.top z]
  constructor
  · rintro ⟨y,xy,yz⟩
    obtain ⟨a,ha,ax,ay⟩ := (left x y).mp xy
    obtain ⟨b,hb,by',bz⟩ := (right y z).mp yz
    exact ⟨a,b,ha,hb,ax,ay.symm.trans ((seam y).trans by'),bz⟩
  · rintro ⟨a,b,ha,hb,ax,ab,bz⟩
    have inLow : G.T.cyl (b,0) ∈ G.T.low := ⟨b,rfl⟩
    rw [G.low] at inLow
    obtain ⟨y,by'⟩ := inLow
    exact ⟨y,(left x y).mpr ⟨a,ha,ax,(seam y).trans (by'.trans ab.symm)⟩,
      (right y z).mpr ⟨b,hb,by',bz⟩⟩

/-- Mark the two families before moving either family through a collar. -/
theorem compositeMarks (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)) :
    ∃ a : Fin (r+s) → Labels.Mark W.X A B k q,
      List.ofFn a = Labels.marks (.join cut l h apart) E.e ∧
      (∀ i : Fin r, Labels.moves (range E.e) (a (i.castAdd s)).disk (D.T.disk i) ∧
        (∀ w x, (a (i.castAdd s)).foot w x ↔
          E.e (C.incoming.map x) = D.T.cyl (D.T.foot i w,0)) ∧
        (∀ w z, (a (i.castAdd s)).free w z ↔
          ∃ y, E.e (cut.i (L.outgoing.map y)) = D.T.disk i (SurgeryData.free w) ∧ g y z)) ∧
      (∀ i : Fin s, Labels.moves (range E.e) (a (i.natAdd r)).disk (G.T.disk i) ∧
        (∀ w x, (a (i.natAdd r)).foot w x ↔
          ∃ y, f x y ∧ E.e (cut.j (R.incoming.map y)) = G.T.cyl (G.T.foot i w,0)) ∧
        (∀ w z, (a (i.natAdd r)).free w z ↔
          E.e (C.outgoing.map z) = G.T.disk i (SurgeryData.free w))) := by
  obtain ⟨a,ea,ma⟩ := D.marked.2.2.2.2.2.2.2
  obtain ⟨b,eb,mb⟩ := G.marked.2.2.2.2.2.2.2
  let u : Labels.Mark W.X A M k q → Labels.Mark W.X A B k q :=
    fun m => ⟨m.foot,fun w z => ∃ y, m.free w y ∧ g y z,m.disk⟩
  let v : Labels.Mark W.X M B k q → Labels.Mark W.X A B k q :=
    fun m => ⟨fun w x => ∃ y, f x y ∧ m.foot w y,m.free,m.disk⟩
  refine ⟨Fin.append (u ∘ a) (v ∘ b),?_,?_,?_⟩
  · change List.ofFn a = Labels.marks l (E.e ∘ cut.i) at ea
    change List.ofFn b = Labels.marks h (E.e ∘ cut.j) at eb
    rw [Labels.marks,← ea,← eb,List.map_ofFn,List.map_ofFn,List.ofFn_add]
    simp only [Fin.append_left',Fin.append_right]
    rfl
  · intro i
    rw [Fin.append_left]
    refine ⟨(ma i).1.mono (range_comp_subset_range cut.i E.e),?_,?_⟩
    · intro w x
      rw [← congrFun cut.base x]
      exact (ma i).2.1 w x
    · exact fun w z => exists_congr fun y => and_congr_left' ((ma i).2.2 w y)
  · intro i
    rw [Fin.append_right]
    refine ⟨(mb i).1.mono (range_comp_subset_range cut.j E.e),?_,?_⟩
    · exact fun w x => exists_congr fun y => and_congr_right' ((mb i).2.1 w y)
    · intro w z
      rw [← congrFun cut.top z]
      exact (mb i).2.2 w z
end

/-- On the cut, every point outside the earlier neighborhood has
an exterior predecessor away from the entire earlier support. Inside
its closure, all points have exterior successors away from the later support. -/
theorem seamRoom (l : Batch k q L r f) {U : Set A.X} {V : Set M.X}
    (away : ∀ y, (¬ ∃ x ∉ closure U, f x y) → y ∉ closure V ∧ ∃ z, g y z)
    (bv : {y | ¬ ∃ z, g y z} ⊆ V) :
    ∃ S : Set M.X, IsOpen S ∧
      (∀ y ∉ S, ∃ x ∉ closure U, f x y) ∧
      Disjoint (closure S) (closure V) ∧
      ∀ y ∈ closure S, ∃ z, g y z := by
  let := M.smooth.topologicalManifold.hausdorff
  let := M.closed.1
  obtain ⟨F⟩ := Labels.outerFaces l id
  obtain ⟨e,he,_⟩ := F.transport
  obtain ⟨rev⟩ := l.reverse
  have no : IsOpen F.newOutside := by
    unfold Labels.OuterFaces.newOutside
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (F.upper i).emb.continuous).isClosed).isOpen_compl
  let D := Subtype.val '' (e '' (Subtype.val ⁻¹' (closure U)ᶜ))
  have od : IsOpen D := no.isOpenMap_subtype_val _
    (e.isOpenMap _ (isClosed_closure.isOpen_compl.preimage continuous_subtype_val))
  have sub : Dᶜ ⊆ (closure V)ᶜ := by
    intro y hy
    refine (away y ?_).1
    rintro ⟨x,hx,xy⟩
    let a : F.oldOutside := ⟨x,(F.domain x).mp ⟨_,xy⟩⟩
    exact hy ⟨e a,⟨a,hx,rfl⟩,rev.unique (he a) xy⟩
  obtain ⟨S,o,b,c⟩ := normal_exists_closure_subset od.isClosed_compl
    isClosed_closure.isOpen_compl sub
  refine ⟨S,o,?_,disjoint_left.mpr fun _ h => c h,?_⟩
  · intro y hy
    have yd : y ∈ D := Classical.byContradiction fun a => hy (b a)
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := yd
    exact ⟨_,hx,he x⟩
  · intro y hy
    exact Classical.byContradiction fun a => c hy (subset_closure (bv a))

namespace Child
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)
  {Y : Type} [TopologicalSpace Y]

include D in
theorem incoming : IsEmbedding (E.e ∘ L.incoming.map) := by
  obtain ⟨j,_,_,emb,eq⟩ := D.marked.1
  exact (show (fun x => j (0,x)) = E.e ∘ L.incoming.map from funext fun x =>
    (eq x).1) ▸ emb 0

/-- A full exterior product parametrized by a given family of incoming points.
Both collars agree with the product at the scale of the child. -/
structure Column (P : Plots Y) (x : Y → A.X) (y : Y → M.X) where
  coord : Y → D.T.N.X
  embedding : IsEmbedding coord
  lower : ∀ w, D.T.cyl (coord w,0) = E.e (L.incoming.map (x w))
  upper : ∀ w, D.T.cyl (coord w,1) = E.e (L.outgoing.map (y w))
  outside : ∀ w i, coord w ∉ closure (D.H.tube i)
  plots : ∀ w, matchesAt P (charts D.T.N.smooth) coord w

variable {P : Plots Y} {x : Y → A.X} {y : Y → M.X}
include D in
theorem column (ex : IsEmbedding x) (px : ∀ w, matchesAt P (charts A.smooth) x w)
    (fx : ∀ w, f (x w) (y w)) (away : ∀ w, x w ∉ U) :
    Nonempty (D.Column P x y) := by
  choose b hb lo hi using fun w => (D.marked.2.2.2.2.2.2.1 _ _).mp (fx w)
  have leq : (fun a => D.T.cyl (a,0)) ∘ b = (E.e ∘ L.incoming.map) ∘ x :=
    funext fun w => (lo w).symm
  have ee := D.incoming
  have eb : IsEmbedding (fun a => D.T.cyl (a,0)) :=
    D.T.cylinder.comp (isEmbedding_prodMkLeft _)
  have em : IsEmbedding b := by
    apply eb.of_comp_iff.mp
    rw [leq]
    exact ee.comp ex
  refine ⟨⟨b,em,fun w => (lo w).symm,fun w => (hi w).symm,?_,?_⟩⟩
  · intro w i hw
    obtain ⟨a,ha,eq⟩ := D.support i _ hw
    exact away w (ee.injective (eq.trans (lo w).symm) ▸ ha)
  · intro w n s u t _
    have e := D.T.bottom _ n s (b ∘ u) t rfl
    rw [← Function.comp_assoc,leq] at e
    exact (px _ n s u t rfl).trans
      ((D.marked.2.2.2.2.1 _ n s (x ∘ u) t rfl).trans e.symm)

namespace Column
variable {D} (F : D.Column P x y)

def map : Y × I → W.X := D.T.cyl ∘ Prod.map F.coord id

theorem emb : IsEmbedding F.map := D.T.cylinder.comp (F.embedding.prodMap .id)

theorem noFoot (w : Y) : F.coord w ∉ ⋃ i, range (D.T.foot i) := by
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact F.outside w i (subset_closure ((D.H.room i).2 hi))

theorem regular (z) :
    matchesAt (pair P (ambient Subtype.val)) (tests (patches W.smooth.smoothStructure.val))
      F.map z := by
  intro n s u t _
  exact (and_congr_left' (F.plots _ n s (Prod.fst ∘ u) t rfl)).trans
    (D.T.product _ (F.noFoot (u t).1) n s (Prod.map F.coord id ∘ u) t rfl)

theorem inside : range F.map ⊆ range E.e := by
  rw [← D.region]
  exact (range_comp_subset_range _ _).trans subset_union_left

theorem clear (i) :
    Disjoint (range F.map) (closure (D.H.rimChart i).zone ∪ range (D.T.disk i)) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨w,t⟩,rfl⟩ (hz|⟨p,hp⟩)
  · exact F.outside w i (subset_closure (D.H.localize i (F.coord w,t) hz))
  · obtain ⟨v,eq,_⟩ := (D.T.glue i (F.coord w,t) p).mp hp.symm
    exact F.noFoot w (mem_iUnion.mpr ⟨i,v,(congrArg Prod.fst eq).symm⟩)

include F in
theorem motion :
    Labels.moves (range E.e) ((E.e ∘ L.incoming.map) ∘ x) ((E.e ∘ L.outgoing.map) ∘ y) := by
  refine ⟨F.map ∘ Prod.swap, F.emb.continuous.comp continuous_swap,
    (range_comp_subset_range _ _).trans F.inside,?_,fun w => ⟨F.lower w,F.upper w⟩⟩
  exact fun t => F.emb.comp (isEmbedding_prodMkLeft t)

def rate (D : Child W l E U) (a : ℝ) : Prop :=
  ∀ z ∉ ⋃ i, D.H.tube i, ∀ t : I,
    (∃ y : ↥D.H.start.base, y.val = D.T.cyl (z,0) ∧
      ∀ u : I, u.val = a*t.val → D.H.start.map (y,t) = D.T.cyl (z,u)) ∧
    (∃ y : ↥D.H.finish.base, y.val = D.T.cyl (z,1) ∧
      ∀ u : I, u.val = 1-a*t.val → D.H.finish.map (y,t) = D.T.cyl (z,u))

theorem collars :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ rate D a ∧ ∀ w t,
      (∃ p : ↥D.H.start.base, p.val = E.e (L.incoming.map (x w)) ∧
        ∀ u : I, u.val = a*(t : I).val → D.H.start.map (p,t) = F.map (w,u)) ∧
      (∃ p : ↥D.H.finish.base, p.val = E.e (L.outgoing.map (y w)) ∧
        ∀ u : I, u.val = 1-a*t.val → D.H.finish.map (p,t) = F.map (w,u)) := by
  obtain ⟨a,ha,sa,ca⟩ := D.H.exterior
  refine ⟨a,ha,sa,ca,fun w t => ?_⟩
  have out : F.coord w ∉ ⋃ i, D.H.tube i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact F.outside w i (subset_closure hi)
  obtain ⟨⟨p,ep,hp⟩,q,eq,hq⟩ := ca _ out t
  exact ⟨⟨p,ep.trans (F.lower w),hp⟩,q,eq.trans (F.upper w),hq⟩

end Column
end Child

section Faces
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)
  (J : Labels.OuterFaces l (E.e ∘ cut.i))
  (K : Labels.OuterFaces h (E.e ∘ cut.j))

theorem Child.faceEquations {E' : Place (patches W.smooth.smoothStructure.val) L}
    (T : Child W l E' U) (Z : Labels.OuterFaces l E'.e) :
    (∀ i w, T.T.cyl (T.T.foot i w,0) = E'.e (L.incoming.map ((Z.lower i).a w))) ∧
    (∀ i w, T.T.disk i (SurgeryData.free w) = E'.e (L.outgoing.map ((Z.upper i).a w))) := by
  obtain ⟨a,ea,ma⟩ := T.marked.2.2.2.2.2.2.2
  have eq : a = Z.label := List.ofFn_injective (ea.trans Z.order.symm)
  subst a
  exact ⟨fun i w => ((ma i).2.1 w _ |>.mp ((Z.foot i w _).mpr rfl)).symm,
    fun i w => ((ma i).2.2 w _ |>.mp ((Z.free i w _).mpr rfl)).symm⟩

/-- Exact agreement of the three ordered pairs of framing families. -/
theorem faceTransport :
    (∀ i : Fin r, (F.lower (i.castAdd s)).a = (J.lower i).a ∧
      ∀ w, g ((J.upper i).a w) ((F.upper (i.castAdd s)).a w)) ∧
    (∀ i : Fin s, (F.upper (i.natAdd r)).a = (K.upper i).a ∧
      ∀ w, f ((F.lower (i.natAdd r)).a w) ((K.lower i).a w)) := by
  let u : Labels.Mark W.X A M k q → Labels.Mark W.X A B k q :=
    fun m => ⟨m.foot,fun w z => ∃ y, m.free w y ∧ g y z,m.disk⟩
  let v : Labels.Mark W.X M B k q → Labels.Mark W.X A B k q :=
    fun m => ⟨fun w x => ∃ y, f x y ∧ m.foot w y,m.free,m.disk⟩
  have eq : F.label = Fin.append (u ∘ J.label) (v ∘ K.label) := by
    apply List.ofFn_injective
    rw [F.order,Labels.marks,← J.order,← K.order,List.map_ofFn,List.map_ofFn,List.ofFn_add]
    simp only [Fin.append_left',Fin.append_right]
    rfl
  constructor
  · intro i
    have a := F.foot (i.castAdd s)
    have b := F.free (i.castAdd s)
    rw [eq,Fin.append_left] at a b
    refine ⟨funext fun w => (a w _).mp ((J.foot i w _).mpr rfl),fun w => ?_⟩
    obtain ⟨y,hy,gy⟩ := (b w _).mpr rfl
    rw [(J.free i w y).mp hy]
    exact gy
  · intro i
    have a := F.foot (i.natAdd r)
    have b := F.free (i.natAdd r)
    rw [eq,Fin.append_right] at a b
    refine ⟨funext fun w => (b w _).mp ((K.free i w _).mpr rfl),fun w => ?_⟩
    obtain ⟨y,fy,hy⟩ := (a w _).mpr rfl
    rw [(K.foot i w y).mp hy]
    exact fy

/-- The entire earlier free face crosses the second trace and the
entire later attaching wall crosses the first, even at the rims. -/
theorem crossings
    (pull : ∀ y ∈ closure V, ∃ x, f x y)
    (sep : ∀ x ∈ closure U, ∀ y ∈ closure V, ¬ f x y) :
    (∀ i : Fin r, Nonempty (G.Column (wallPlots q k) (J.upper i).a
      (F.upper (i.castAdd s)).a)) ∧
    (∀ i : Fin s, Nonempty (D.Column (wallPlots k q) (F.lower (i.natAdd r)).a
      (K.lower i).a)) := by
  have tr := faceTransport F J K
  constructor
  · intro i
    apply G.column (J.upper i).emb (J.upper i).smooth (tr.1 i).2
    intro w hw
    exact (J.image _).mp (pull _ (subset_closure hw))
      (mem_iUnion.mpr ⟨i,w,rfl⟩)
  · intro i
    apply D.column (F.lower _).emb (F.lower _).smooth (tr.2 i).2
    intro w hw
    have eq := (G.faceEquations K).1 i w
    obtain ⟨y,hy,ey⟩ := G.support i _ (subset_closure ((G.H.room i).2 (mem_range_self w)))
    have e : y = (K.lower i).a w := G.incoming.injective (ey.trans eq)
    exact sep _ (subset_closure hw) _ (subset_closure (e ▸ hy)) ((tr.2 i).2 w)

end Faces

namespace DiskMotion

def scale (t : I) (w : Disk k) : Disk k :=
  ⟨t.val • w.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right t.property.1 w.property).trans t.property.2⟩

def shrink (t : I) (w : Handle k q) : Handle k q :=
  (scale t w.1,scale t w.2)

theorem bound (t : I) (w : Disk k) : ‖(scale t w).val‖ ≤ t.val := by
  change ‖t.val • w.val‖ ≤ t.val
  rw [norm_smul,Real.norm_of_nonneg t.property.1]
  exact mul_le_of_le_one_right t.property.1 w.property

theorem compress {X : Type} [TopologicalSpace X] {b : Handle k q → X} {S : Set X}
    (hb : IsEmbedding b) (sub : range b ⊆ S) (a : I) (ha : 0 < a.val) :
    Labels.moves S b (b ∘ shrink a) := by
  let time : I → I := fun t => ⟨1 - t.val * (1-a.val),by
    constructor
    · nlinarith [t.property.1,t.property.2]
    · nlinarith [t.property.1,a.property.2]⟩
  have pos (t : I) : 0 < (time t).val := by
    change 0 < 1 - t.val * (1-a.val)
    nlinarith [t.property.2,a.property.2]
  have ct : Continuous time := by unfold time; fun_prop
  let m : I × Handle k q → Handle k q := fun p => shrink (time p.1) p.2
  have cm : Continuous m := by unfold m shrink scale; fun_prop
  refine ⟨b ∘ m,hb.continuous.comp cm,(range_comp_subset_range _ _).trans sub,?_,?_⟩
  · intro t
    apply hb.comp (f := shrink (time t))
    have c : Continuous (@shrink k q (time t)) := cm.comp (continuous_const.prodMk continuous_id)
    apply (c.isClosedEmbedding _).isEmbedding
    intro w z e
    exact Prod.ext
      (Subtype.ext (smul_right_injective _ (pos t).ne' (congrArg (fun p : Handle k q => p.1.val) e)))
      (Subtype.ext (smul_right_injective _ (pos t).ne' (congrArg (fun p : Handle k q => p.2.val) e)))
  · intro w
    have e : time 1 = a := Subtype.ext (by simp [time])
    change b (shrink (time 0) w) = b w ∧ b (shrink (time 1) w) = b (shrink a w)
    rw [e]
    exact ⟨congrArg b (Prod.ext (Subtype.ext (by simp [shrink,scale,time]))
      (Subtype.ext (by simp [shrink,scale,time]))),rfl⟩

/-- A collar change which fixes a central patch of a handle preserves
its disk up to a path of embeddings in the given region. -/
theorem localAgreement {X : Type} [TopologicalSpace X] {b c : Handle k q → X} {S : Set X}
    (hb : IsEmbedding b) (hc : IsEmbedding c) (sb : range b ⊆ S) (sc : range c ⊆ S)
    (agree : ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → b w = c w) : Labels.moves S b c := by
  obtain ⟨a,ha,eq⟩ := agree
  have e : b ∘ shrink a = c ∘ shrink a :=
    funext fun w => eq _ (bound a w.1) (bound a w.2)
  have p := compress hb sb a ha
  rw [e] at p
  exact p.trans (compress hc sc a ha).symm

end DiskMotion
section Boundary
variable {l : Batch k q L r f}
  {E : Place (patches W.smooth.smoothStructure.val) L}
  (F : Labels.OuterFaces l E.e)
  (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q r)
  (u : A.X ≃ T.N.X)
  (base : ∀ x, T.cyl (u x,0) = E.e (L.incoming.map x))
  (feet : ∀ i w, T.foot i w = u ((F.lower i).a w))
  (free : ∀ i w, T.disk i (SurgeryData.free w) = E.e (L.outgoing.map ((F.upper i).a w)))
  (lines : ∀ x y, f x y → T.cyl (u x,1) = E.e (L.outgoing.map y))

include feet in
theorem exteriorDomain (x : A.X) :
    (∃ y, f x y) ↔ u x ∉ ⋃ i, range (T.foot i) := by
  rw [F.domain]
  simp only [mem_iUnion, mem_range, feet, u.injective.eq_iff]

include feet lines base in
theorem graphOfLines (inj : Function.Injective (E.e ∘ L.outgoing.map)) (x : A.X) (y : M.X) :
    f x y ↔ ∃ z, z ∉ ⋃ i, range (T.foot i) ∧
      E.e (L.incoming.map x) = T.cyl (z,0) ∧ E.e (L.outgoing.map y) = T.cyl (z,1) := by
  constructor
  · intro h
    exact ⟨u x,(exteriorDomain F T u feet x).mp ⟨y,h⟩,(base x).symm,(lines x y h).symm⟩
  · rintro ⟨z,hz,e,b⟩
    have a : u x = z := congrArg Prod.fst (T.cylinder.injective ((base x).trans e))
    subst z
    obtain ⟨y',h⟩ := (exteriorDomain F T u feet x).mpr hz
    exact inj ((lines x y' h).symm.trans b.symm) ▸ h

include feet lines free in
theorem highOfLines : T.high = E.high := by
  apply Set.Subset.antisymm
  · rintro _ (⟨⟨z,t⟩,⟨ht,hz⟩,rfl⟩|h)
    · change t = 1 at ht
      subst t
      by_cases old : z ∈ ⋃ i, range (T.foot i)
      · obtain ⟨i,w,rfl⟩ := mem_iUnion.mp old
        have norm : ‖w.2.val‖ = 1 := w.2.property.eq_or_lt.resolve_right fun lt =>
          hz (mem_iUnion.mpr ⟨i,w,lt,rfl⟩)
        let v : Wall q k := (⟨w.2.val,norm⟩,⟨w.1.val,w.1.property.le⟩)
        have glue := (T.glue i (T.foot i w,1) (SurgeryData.free v)).mpr ⟨w,rfl,rfl⟩
        exact ⟨_,(glue.trans (free i v)).symm⟩
      · obtain ⟨x,rfl⟩ := u.surjective z
        obtain ⟨y,h⟩ := (exteriorDomain F T u feet x).mpr old
        exact ⟨y,(lines x y h).symm⟩
    · obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp h
      exact ⟨_,(free i (⟨p.2.val,hp⟩,p.1)).symm⟩
  · rintro _ ⟨y,rfl⟩
    by_cases h : y ∈ ⋃ i, range (F.upper i).a
    · obtain ⟨i,w,rfl⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,SurgeryData.free w,w.1.property,free i w⟩)
    · obtain ⟨x,hx⟩ := (F.image y).mpr h
      refine Or.inl ⟨(u x,1),⟨rfl,?_⟩,lines x y hx⟩
      intro a
      obtain ⟨i,w,_,eq⟩ := mem_iUnion.mp a
      exact (exteriorDomain F T u feet x).mp ⟨y,hx⟩ (mem_iUnion.mpr ⟨i,w,eq⟩)
end Boundary
namespace EndCollar
open Filter

variable {Y : Body.{0} (d+1)} (Z : Face Y M)
  (m : M.X × I → Y.X)

/-- Extract a genuine open collar from a regular closed product.
The assumed neighborhood condition is only at time zero. -/
theorem shorten (em : IsEmbedding m) (start : ∀ x, m (x,0) = Z.map x)
    (near : ∀ x, range m ∈ 𝓝 (Z.map x))
    (sm : ∀ p, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts Y.smooth) m p) :
    ∃ c : Collar M.smooth Y Z.map, c.width ≤ 1 ∧
      ∀ (p : M.X × Ico (0:ℝ) c.width) t, (t : I).val = p.2.val → c.j p = m (p.1,t) := by
  let := M.closed.1
  obtain ⟨D⟩ := TraceMorse.faceCollar Z
  let O := interior (range m) ∩ range D.j
  have op : IsOpen O := isOpen_interior.inter D.product.1.isOpen_range
  have zero : univ ×ˢ ({0} : Set I) ⊆ m ⁻¹' O := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    rw [mem_preimage,start]
    exact ⟨mem_interior_iff_mem_nhds.mpr (near x),_,D.base x⟩
  obtain ⟨u,v,_,ov,bu,bv,sub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (op.preimage em.continuous) zero
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (bv (mem_singleton (0:I))))
  let a := min δ 1
  have ha : 0 < a := lt_min hδ zero_lt_one
  have sa : a ≤ 1 := min_le_right _ _
  let inc : Ico (0:ℝ) a → I := fun t => ⟨t.val,t.property.1,t.property.2.le.trans sa⟩
  have ei : IsEmbedding inc := IsEmbedding.subtypeVal.of_comp_iff.mp
    (show IsEmbedding (@Subtype.val ℝ (· ∈ Ico (0:ℝ) a)) from .subtypeVal)
  let j := Prod.map (id : M.X → M.X) inc
  have ej : IsEmbedding j := IsEmbedding.id.prodMap ei
  have oj : IsOpen (range j) := by
    have eq : range j = {p : M.X × I | p.2.val < a} := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        exact q.2.property.2
      · intro h
        exact ⟨(p.1,⟨p.2.val,p.2.property.1,h⟩),rfl⟩
    rw [eq]
    exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have inside (p) : m (j p) ∈ O := by
    apply sub
    refine ⟨bu (mem_univ _),ball ?_⟩
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |p.2.val - 0| < δ
    rw [sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_left _ _)
  have openMap : IsOpen (range (m ∘ j)) := by
    obtain ⟨c,oc,eq⟩ := em.isInducing.image_eq_isOpen_inter_range oj
    have small : range (m ∘ j) ⊆ interior (range m) := by
      rintro _ ⟨p,rfl⟩
      exact (inside p).1
    rw [range_comp,eq] at small ⊢
    rw [show c ∩ range m = c ∩ interior (range m) from
      Subset.antisymm (fun _ h => ⟨h.1,small h⟩) (inter_subset_inter_right _ interior_subset)]
    exact oc.inter isOpen_interior
  have inward (p) : m (j p) ∈ boundary Y.smooth ↔ p.2.val = 0 := by
    constructor
    · intro h
      obtain ⟨⟨x,t⟩,eq⟩ := (inside p).2
      have ht : t.val = 0 := (D.inward _).mp (eq.symm ▸ h)
      have et : t = ⟨0,le_rfl,D.pos⟩ := Subtype.ext ht
      rw [et,D.base,← start] at eq
      exact congrArg (fun z : M.X × I => z.2.val) (em.injective eq.symm)
    · intro h
      have e : j p = (p.1,0) := Prod.ext rfl (Subtype.ext h)
      rw [e,start]
      exact (Z.incl p.1).property
  exact ⟨⟨a,ha,m ∘ j,start,inward,⟨em.comp ej,openMap⟩,
    fun _ n s f t _ => sm _ n s (j ∘ f) t rfl⟩,sa,
    fun p t e => congrArg m (Prod.ext rfl (Subtype.ext e.symm))⟩

variable (E : Place (patches W.smooth.smoothStructure.val) L)
  (Z' : Face L.W B) (R : ProductRegion W.X)
  (endData : IsEnd (patches W.smooth.smoothStructure.val) ∅
    (range (E.e ∘ Z'.map)) (range E.e) R)
  (param : ∀ x, matchesAt (charts B.smooth) (tests (patches W.smooth.smoothStructure.val))
    (E.e ∘ Z'.map) x)
  (emb : IsEmbedding (E.e ∘ Z'.map))

include endData param emb in
theorem full :
    ∃ v : B.X × I → L.W.X, IsEmbedding v ∧
      (∀ x, v (x,0) = Z'.map x) ∧ (∀ x, range v ∈ 𝓝 (Z'.map x)) ∧
      (∀ p, matchesAt (pair (charts B.smooth) (ambient Subtype.val)) (charts L.W.smooth) v p) ∧
      ∀ x t (b : ↥R.base), b.val = E.e (Z'.map x) → E.e (v (x,t)) = R.map (b,t) := by
  let b : B.X → R.base := fun x => ⟨E.e (Z'.map x),by
    rw [endData.1]
    exact mem_range_self x⟩
  have be : IsEmbedding b := IsEmbedding.subtypeVal.of_comp_iff.mp emb
  let j := Prod.map b (id : I → I)
  have ej : IsEmbedding j := be.prodMap .id
  have sj : Function.Surjective j := by
    rintro ⟨⟨y,hy⟩,t⟩
    rw [endData.1] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨(x,t),rfl⟩
  choose v hv using fun p => endData.2.2.1 (mem_range_self (j p))
  have eq : E.e ∘ v = R.map ∘ j := funext hv
  have ev : IsEmbedding v := E.emb.of_comp_iff.mp (eq.symm ▸ R.emb.comp ej)
  have st (x) : v (x,0) = Z'.map x := E.emb.injective ((hv _).trans (R.zero (b x)))
  have near (x) : range v ∈ 𝓝 (Z'.map x) := by
    obtain ⟨u,hu,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (endData.2.2.2.1 _ (mem_range_self x))
    have hpre : E.e ⁻¹' u ∈ 𝓝 (Z'.map x) := E.emb.continuous.continuousAt hu
    apply Filter.mem_of_superset hpre
    intro y hy
    obtain ⟨q,hq⟩ := sub (show E.e y ∈ u ∩ range E.e from ⟨hy,mem_range_self y⟩)
    obtain ⟨p,rfl⟩ := sj q
    exact ⟨p,E.emb.injective ((hv p).trans hq)⟩
  have sm (p) : matchesAt (pair (charts B.smooth) (ambient Subtype.val)) (charts L.W.smooth) v p := by
    intro n s f t _
    have ep := E.plots _ n s (v ∘ f) t rfl
    rw [← Function.comp_assoc,eq] at ep
    exact (and_congr_left' (param _ n s (Prod.fst ∘ f) t rfl)).trans
      ((endData.2.1 _ n s (j ∘ f) t rfl).trans ep.symm)
  exact ⟨v,ev,st,near,sm,fun x t a ea =>
    (hv _).trans (congrArg R.map (Prod.ext (Subtype.ext ea.symm) rfl))⟩

include endData param emb in
theorem recover :
    ∃ c : Collar B.smooth L.W Z'.map, c.width ≤ 1 ∧
      ∀ (p : B.X × Ico (0:ℝ) c.width) (t : I) (b : ↥R.base),
        t.val = p.2.val → b.val = E.e (Z'.map p.1) →
        E.e (c.j p) = R.map (b,t) := by
  obtain ⟨v,ev,st,near,sm,hv⟩ := full E Z' R endData param emb
  obtain ⟨c,sc,ec⟩ := shorten Z' v ev st near sm
  refine ⟨c,sc,?_⟩
  intro p t a et ea
  rw [ec p t et]
  exact hv _ _ _ ea

include endData param emb in
/-- Match the physical end product to any selected collar. The ambient
change is supported in the prescribed open set in the child body. -/
theorem straighten (c : Collar B.smooth L.W Z'.map) (O : Set L.W.X) (op : IsOpen O)
    (sub : range Z'.map ⊆ O) :
    ∃ (φ : L.W.X → L.W.X) (δ : ℝ), IsDiffeomorphism L.W.smooth L.W.smooth φ ∧
      closure {z | φ z ≠ z} ⊆ O ∧ EqOn φ id (range Z'.map) ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ c.width ∧
      ∀ x (t : I) (s : Ico (0:ℝ) c.width) (b : ↥R.base) z,
        t.val = s.val → t.val < δ → b.val = E.e (Z'.map x) →
        E.e z = R.map (b,t) → φ z = c.j (x,s) := by
  let := B.closed.1
  obtain ⟨a,sa,eq⟩ := recover E Z' R endData param emb
  obtain ⟨φ,δ,diff,supp,fix,pos,small,sc,agree⟩ :=
    CollarComparison.compareCollars a c univ isCompact_univ O op (by rwa [image_univ])
  rw [image_univ] at fix
  refine ⟨φ,δ,diff,supp,fix,pos,small.trans sa,sc,?_⟩
  intro x t s b z ets lt eb ez
  let u : Ico (0:ℝ) a.width := ⟨t.val,t.property.1,lt.trans_le small⟩
  have e : z = a.j (x,u) := E.emb.injective (ez.trans (eq (x,u) t b rfl eb).symm)
  rw [e]
  exact agree x (mem_univ _) u s ets lt

end EndCollar

namespace Child
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)

include D in
theorem outgoing : IsEmbedding (E.e ∘ L.outgoing.map) := by
  obtain ⟨j,_,_,emb,eq⟩ := D.marked.2.1
  exact (show (fun x => j (0,x)) = E.e ∘ L.outgoing.map from funext fun x =>
    (eq x).1) ▸ emb 0

theorem alignFinish (c : Collar M.smooth L.W L.outgoing.map) (O : Set L.W.X)
    (op : IsOpen O) (sub : range L.outgoing.map ⊆ O) :
    ∃ (φ : L.W.X → L.W.X) (δ : ℝ), IsDiffeomorphism L.W.smooth L.W.smooth φ ∧
      closure {z | φ z ≠ z} ⊆ O ∧ EqOn φ id (range L.outgoing.map) ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ c.width ∧
      ∀ x (t : I) (s : Ico (0:ℝ) c.width) (b : ↥D.H.finish.base) z,
        t.val = s.val → t.val < δ → b.val = E.e (L.outgoing.map x) →
        E.e z = D.H.finish.map (b,t) → φ z = c.j (x,s) := by
  have h := D.H.top
  rw [D.high,D.region] at h
  exact EndCollar.straighten E L.outgoing D.H.finish h D.marked.2.2.2.2.2.1
    D.outgoing c O op sub

theorem alignStart (c : Collar A.smooth L.W L.incoming.map) (O : Set L.W.X)
    (op : IsOpen O) (sub : range L.incoming.map ⊆ O) :
    ∃ (φ : L.W.X → L.W.X) (δ : ℝ), IsDiffeomorphism L.W.smooth L.W.smooth φ ∧
      closure {z | φ z ≠ z} ⊆ O ∧ EqOn φ id (range L.incoming.map) ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ c.width ∧
      ∀ x (t : I) (s : Ico (0:ℝ) c.width) (b : ↥D.H.start.base) z,
        t.val = s.val → t.val < δ → b.val = E.e (L.incoming.map x) →
        E.e z = D.H.start.map (b,t) → φ z = c.j (x,s) := by
  have h := D.H.bottom
  rw [D.low,D.region] at h
  exact EndCollar.straighten E L.incoming D.H.start h D.marked.2.2.2.2.1
    D.incoming c O op sub

end Child

section Assembly
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

/-- Reduce the marking of a geometric union to its endpoint values and
agreement on small central disks. No isotopies are required as inputs. -/
theorem assemble {O : Set A.X}
    (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q (r+s))
    (H : AttachmentCharts T) (region : T.region = range E.e)
    (u : A.X ≃ T.N.X)
    (base : ∀ x, T.cyl (u x,0) = E.e (C.incoming.map x))
    (feet : ∀ i w, T.foot i w = u ((F.lower i).a w))
    (free : ∀ i w, T.disk i (SurgeryData.free w) = E.e (C.outgoing.map ((F.upper i).a w)))
    (lines : ∀ x y z, f x y → g y z → T.cyl (u x,1) = E.e (C.outgoing.map z))
    (room : ∀ i, closure (H.tube i) ⊆ u '' O)
    (earlier : ∀ i : Fin r, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → D.T.disk i w = T.disk (i.castAdd s) w)
    (later : ∀ i : Fin s, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → G.T.disk i w = T.disk (i.natAdd r) w) :
    Nonempty (Child W (.join cut l h apart) E O) := by
  have low : T.low = E.low := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := u.surjective a
      exact ⟨x,(base x).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨u x,base x⟩
  have ends : ∀ x z, (∃ y, f x y ∧ g y z) → T.cyl (u x,1) = E.e (C.outgoing.map z) := by
    rintro x z ⟨y,xy,yz⟩
    exact lines x y z xy yz
  have high := highOfLines F T u feet free ends
  have inc : E.e ∘ C.incoming.map = (E.restrict cut.left).e ∘ L.incoming.map :=
    congrArg (fun a => E.e ∘ a) cut.base.symm
  have out : E.e ∘ C.outgoing.map = (E.restrict cut.right).e ∘ R.outgoing.map :=
    congrArg (fun a => E.e ∘ a) cut.top.symm
  have li : IsEmbedding (E.e ∘ C.incoming.map) := inc.symm ▸ D.incoming
  have hi : IsEmbedding (E.e ∘ C.outgoing.map) := out.symm ▸ G.outgoing
  refine ⟨⟨T,low,high,region,H,?_,Labels.moves.const li (range_comp_subset_range _ _),
    Labels.moves.const hi (range_comp_subset_range _ _),low.symm,high.symm,?_,?_,
    graphOfLines F T u base feet ends hi.injective,F.label,F.order,?_⟩⟩
  · intro i z hz
    obtain ⟨x,hx,rfl⟩ := room i hz
    exact ⟨x,hx,(base x).symm⟩
  · rw [inc]
    exact D.marked.2.2.2.2.1
  · rw [out]
    exact G.marked.2.2.2.2.2.1
  · intro i
    refine ⟨?_,?_,?_⟩
    · obtain ⟨a,ea,left,right⟩ := compositeMarks D G apart
      have eq := List.ofFn_injective (ea.trans F.order.symm)
      subst a
      have sub (j) : range (T.disk j) ⊆ range E.e := by
        rw [← region]
        exact (subset_iUnion (fun i => range (T.disk i)) j).trans subset_union_right
      refine Fin.addCases (motive := fun j =>
        Labels.moves (range E.e) (F.label j).disk (T.disk j)) ?_ ?_ i
      · intro j
        exact (left j).1.trans (DiskMotion.localAgreement (D.T.disks j) (T.disks _)
          (left j).1.target (sub _) (earlier j))
      · intro j
        exact (right j).1.trans (DiskMotion.localAgreement (G.T.disks j) (T.disks _)
          (right j).1.target (sub _) (later j))
    · intro w x
      rw [F.foot,feet,base]
      exact eq_comm.trans li.injective.eq_iff.symm
    · intro w y
      rw [F.free,free]
      exact eq_comm.trans hi.injective.eq_iff.symm
end Assembly

namespace Child
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)

/-- Keep this compact subset of the placed trace fixed when changing collars. -/
def centers : Set W.X := ⋃ i, D.T.disk i '' {w | ‖w.1.val‖ ≤ 1/2 ∧ ‖w.2.val‖ ≤ 1/2}

theorem compactCenters : IsCompact D.centers := by
  apply isCompact_iUnion
  intro i
  apply IsCompact.image _ (D.T.disks i).continuous
  apply IsClosed.isCompact
  have h₁ : Continuous (fun w : Handle k q => ‖w.1.val‖) := by fun_prop
  have h₂ : Continuous (fun w : Handle k q => ‖w.2.val‖) := by fun_prop
  exact (isClosed_le h₁ continuous_const).inter (isClosed_le h₂ continuous_const)

theorem centersAway : Disjoint D.centers (D.T.low ∪ D.T.high) := by
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨i,w,⟨hw,hv⟩,rfl⟩ := mem_iUnion.mp hx
  have away (p) (e : D.T.cyl p = D.T.disk i w) : False := by
    obtain ⟨a,_,rfl⟩ := (D.T.glue i p w).mp e
    change ‖a.1.val‖ ≤ 1/2 at hw
    linarith [a.1.property]
  rintro (⟨z,e⟩|⟨p,_,e⟩|hd)
  · exact away _ e
  · exact away _ e
  · obtain ⟨j,u,hu,eq⟩ := mem_iUnion.mp hd
    by_cases ji : j = i
    · subst j
      have h := (D.T.disks i).injective eq
      subst u
      change ‖w.2.val‖ = 1 at hu
      linarith
    exact disjoint_left.mp (D.T.separate ji) ⟨_,eq⟩ (mem_range_self _)

theorem endsApart : Disjoint D.T.low D.T.high := by
  apply disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ (⟨p,⟨ht,_⟩,eq⟩|hd)
  · exact zero_ne_one ((congrArg Prod.snd (D.T.cylinder.injective eq.symm)).trans ht)
  · obtain ⟨j,u,_,eq⟩ := mem_iUnion.mp hd
    obtain ⟨w,hw,_⟩ := (D.T.glue j _ _).mp eq.symm
    exact zero_ne_one (congrArg Prod.snd hw)

theorem safeNeighborhoods :
    ∃ O P : Set L.W.X, IsOpen O ∧ IsOpen P ∧ range L.incoming.map ⊆ O ∧
      range L.outgoing.map ⊆ P ∧ Disjoint (closure O) (closure P) ∧
      Disjoint (closure O ∪ closure P) (E.e ⁻¹' D.centers) := by
  let := L.W.smooth.topologicalManifold.hausdorff
  let := W.smooth.topologicalManifold.hausdorff
  let := L.compact
  let := A.closed.1
  let := M.closed.1
  have lo : IsClosed (range L.incoming.map) :=
    (isCompact_range (E.emb.continuous_iff.mpr D.incoming.continuous)).isClosed
  have hi : IsClosed (range L.outgoing.map) :=
    (isCompact_range (E.emb.continuous_iff.mpr D.outgoing.continuous)).isClosed
  have cs := D.compactCenters.isClosed.preimage E.emb.continuous
  have dis := D.endsApart
  have ca := D.centersAway
  rw [D.low,D.high] at dis ca
  have small : range L.incoming.map ⊆ (range L.outgoing.map ∪ E.e ⁻¹' D.centers)ᶜ := by
    rintro _ ⟨x,rfl⟩ (⟨y,eq⟩|hc)
    · exact disjoint_left.mp dis (mem_range_self x) ⟨y,congrArg E.e eq⟩
    · exact disjoint_left.mp ca hc (Or.inl (mem_range_self x))
  obtain ⟨O,oo,bo,co⟩ := normal_exists_closure_subset lo (hi.union cs).isOpen_compl small
  have small' : range L.outgoing.map ⊆ (closure O ∪ E.e ⁻¹' D.centers)ᶜ := by
    rintro _ ⟨y,rfl⟩ (ho|hc)
    · exact co ho (Or.inl (mem_range_self y))
    · exact disjoint_left.mp ca hc (Or.inr (mem_range_self y))
  obtain ⟨P,op,bp,cp⟩ := normal_exists_closure_subset hi
    (isClosed_closure.union cs).isOpen_compl small'
  refine ⟨O,P,oo,op,bo,bp,disjoint_left.mpr (fun _ ho hp => cp hp (.inl ho)),?_⟩
  apply disjoint_left.mpr
  rintro _ (ho|hp) hc
  · exact co ho (.inr hc)
  · exact cp hp (.inr hc)

end Child
section Strips
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)

def levelPlots (M : Closed.{0} d) (S : Set M.X) : Plots ↥S :=
  fun s f t => charts M.smooth s (Subtype.val ∘ f) t

/-- Two closed portions of the actual cut with overlapping interiors.
On the first, the earlier trace is a full regular product. On the
second, the later trace is a full regular product. The equations
identify their ends on the overlap in the given placement. -/
theorem seamStrips
    (away : ∀ y, (¬ ∃ x ∉ closure U, f x y) → y ∉ closure V ∧ ∃ z, g y z)
    (bv : {y | ¬ ∃ z, g y z} ⊆ V) :
    ∃ (P Q : Set M.X) (x : ↥P → A.X) (z : ↥Q → B.X)
      (a : D.Column (levelPlots M P) x Subtype.val)
      (b : G.Column (levelPlots M Q) Subtype.val z),
      IsCompact P ∧ IsCompact Q ∧ interior P ∪ interior Q = univ ∧
      (∀ p : ↥P, x p ∉ closure U ∧ f (x p) p.val) ∧
      (∀ q : ↥Q, q.val ∉ closure V ∧ g q.val (z q)) ∧
      (∀ p q, a.map (p,1) = b.map (q,0) ↔ p.val = q.val) ∧
      ∀ p t q u, a.map (p,t) = b.map (q,u) ↔ t = 1 ∧ u = 0 ∧ p.val = q.val := by
  let := M.smooth.topologicalManifold.hausdorff
  let := A.smooth.topologicalManifold.hausdorff
  let := M.closed.1
  obtain ⟨S,os,left,dis,_⟩ := seamRoom l away bv
  obtain ⟨N,on',sn,dn⟩ := normal_exists_closure_subset isClosed_closure
    isClosed_closure.isOpen_compl (disjoint_left.mp dis)
  let P := Sᶜ
  let Q := closure N
  have cp : IsCompact P := os.isClosed_compl.isCompact
  let := isCompact_iff_compactSpace.mp cp
  choose x hx fx using fun p : ↥P => left p.val p.property
  have right (q : ↥Q) : ∃ z, g q.val z :=
    Classical.byContradiction fun no => dn q.property (subset_closure (bv no))
  choose z gz using right
  have cx : Continuous x := (Labels.graphContinuous l x Subtype.val fx).mpr continuous_subtype_val
  obtain ⟨rev⟩ := l.reverse
  have ex : IsEmbedding x := (cx.isClosedEmbedding (fun p q eq =>
    Subtype.ext (rev.unique (fx p) (eq.symm ▸ fx q)))).isEmbedding
  have px : ∀ p, matchesAt (levelPlots M P) (charts A.smooth) x p := by
    intro p n s m t _
    exact (Labels.graphPlots l (x ∘ m) (Subtype.val ∘ m) (fun w => fx (m w)) t).symm
  obtain ⟨a⟩ := D.column ex px fx (fun p hu => hx p (subset_closure hu))
  obtain ⟨b⟩ := G.column (P := levelPlots M Q) IsEmbedding.subtypeVal
    (fun _ _ _ _ _ _ => Iff.rfl) gz (fun q hv => dn q.property (subset_closure hv))
  have cover : interior P ∪ interior Q = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ closure S
    · exact Or.inr (interior_maximal subset_closure on' (sn hy))
    · exact Or.inl (interior_maximal (compl_subset_compl.mpr subset_closure)
        isClosed_closure.isOpen_compl hy)
  have meet (p : ↥P) (q : ↥Q) : a.map (p,1) = b.map (q,0) ↔ p.val = q.val := by
    change D.T.cyl (a.coord p,1) = G.T.cyl (b.coord q,0) ↔ _
    rw [a.upper,b.lower]
    have eq : (E.restrict cut.left).e (L.outgoing.map p.val) =
        (E.restrict cut.right).e (R.incoming.map p.val) :=
      congrArg E.e ((cut.meet _ _).mpr ⟨p.val,rfl,rfl⟩)
    rw [eq]
    exact G.incoming.injective.eq_iff
  refine ⟨P,Q,x,z,a,b,cp,isClosed_closure.isCompact,cover,fun p => ⟨hx p,fx p⟩,
    fun q => ⟨dn q.property,gz q⟩,meet,?_⟩
  intro p t q u
  constructor
  · intro eq
    obtain ⟨c,hc⟩ := a.inside (mem_range_self (p,t))
    obtain ⟨e,he⟩ := b.inside (mem_range_self (q,u))
    obtain ⟨y,rfl,rfl⟩ := (cut.meet c e).mp (E.emb.injective (hc.trans (eq.trans he.symm)))
    have eu : u = 0 := by
      have e0 : G.T.cyl (b.coord q,u) = (E.restrict cut.right).e (R.incoming.map y) := he.symm
      have low : G.T.cyl (b.coord q,u) ∈ G.T.low := by rw [G.low]; exact ⟨y,e0.symm⟩
      obtain ⟨w,hw⟩ := low
      exact congrArg Prod.snd (G.T.cylinder.injective hw.symm)
    subst u
    have et : t = 1 := by
      have high : D.T.cyl (a.coord p,t) ∈ D.T.high := by rw [D.high]; exact ⟨y,hc⟩
      rcases high with ⟨w,hw,ew⟩|hd
      · exact (congrArg Prod.snd (D.T.cylinder.injective ew.symm)).trans hw.1
      obtain ⟨i,w,_,ew⟩ := mem_iUnion.mp hd
      exact (disjoint_left.mp (a.clear i) (mem_range_self (p,t)) (.inr ⟨w,ew⟩)).elim
    subst t
    exact ⟨rfl,rfl,(meet p q).mp eq⟩
  · rintro ⟨rfl,rfl,ep⟩
    exact (meet p q).mpr ep

end Strips
open SmoothManifolds in
/-- The two complementary weights are supported strictly inside the
domains of the corresponding product strips. Thus their transition
takes place wholly within the common exterior. -/
theorem stripWeights (M : Closed.{0} d) (P Q : Set M.X)
    (cover : interior P ∪ interior Q = univ) :
    ∃ η : M.X → I,
      PartitionData.ScalarSmooth M.smooth.smoothStructure.val (fun y => (η y).val) ∧
      tsupport (fun y => (η y).val) ⊆ interior Q ∧
      tsupport (fun y => 1 - (η y).val) ⊆ interior P ∧
      (∀ y ∉ interior P, ∀ᶠ x in 𝓝 y, η x = 1) ∧
      (∀ y ∉ interior Q, ∀ᶠ x in 𝓝 y, η x = 0) ∧
      closure {x | η x ≠ 0 ∧ η x ≠ 1} ⊆ interior P ∩ interior Q := by
  let := M.closed.1
  have sub : (interior P)ᶜ ⊆ interior Q := by
    intro x hx
    exact (show x ∈ interior P ∪ interior Q by rw [cover]; trivial).resolve_left hx
  obtain ⟨η,s,_,b,V,o,v,h⟩ := Differential.fixedCutoff M.smooth _ _
    isOpen_interior.isClosed_compl.isCompact isOpen_interior sub
  have small : tsupport (fun y => 1 - (η y).val) ⊆ interior P := by
    have hv : Function.support (fun y => 1 - (η y).val) ⊆ Vᶜ := by
      intro y hy yv
      exact hy (sub_eq_zero.mpr (h y yv).symm)
    exact (closure_minimal hv o.isClosed_compl).trans
      (fun y hy => Classical.byContradiction fun ny => hy (v ny))
  refine ⟨η,s,b,small,?_,?_,?_⟩
  · intro y hy
    exact (o.eventually_mem (v hy)).mono fun x hx => Subtype.ext (h x hx)
  · intro y hy
    have e : y ∉ tsupport (fun x => (η x).val) := fun m => hy (b m)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with x hx
    exact Subtype.ext (Classical.byContradiction fun ne => hx (subset_closure ne))
  · intro y hy
    constructor
    · apply small
      exact closure_mono (show {x | η x ≠ (0:I) ∧ η x ≠ (1:I)} ⊆
        Function.support (fun x => 1 - (η x).val) from
        fun x hx h0 => hx.2 (Subtype.ext (sub_eq_zero.mp h0).symm)) hy
    · apply b
      exact closure_mono (show {x | η x ≠ (0:I) ∧ η x ≠ (1:I)} ⊆
        Function.support (fun x => (η x).val) from fun x hx h0 => hx.1 (Subtype.ext h0)) hy

namespace CutStrip
open C3_1 JointTopology.Surgery.TraceCharts.Prepared Reorder.Sort
open private enlarge from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
open private endsRange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange
open JointTopology.Surgery.Strip

/-- Adjoin only the start collar of the right child. The resulting body
has a complete product layer, even when neither child is a product. -/
theorem adjoin (cut : Cut L R C) (v : M.X × I → R.W.X)
    (ev : IsEmbedding v) (st : ∀ x, v (x,0) = R.incoming.map x)
    (near : ∀ x, range v ∈ 𝓝 (R.incoming.map x))
    (sm : ∀ p, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts R.W.smooth) v p) :
    ∃ (Y : Body.{0} (d+1)) (S : HandleData.Layer L.W Y M) (o : Y.X → C.W.X),
      IsEmbedding o ∧ o ∘ S.old = cut.i ∧ o ∘ S.strip = cut.j ∘ v ∧
      (∀ x, matchesAt (charts Y.smooth) (charts C.W.smooth) o (S.old x)) ∧
      (∀ x, S.old (L.incoming.map x) ∈ boundary Y.smooth) ∧
      Nonempty (Signed S) := by
  let := L.compact
  obtain ⟨p⟩ := JointTopology.Surgery.TraceCharts.productCylinder M
  let Z : Body.{0} (d+1) := ⟨M.X × I,.halfSpace,p.S⟩
  have hp : initialProduct M Z id :=
    ⟨⟨IsOpenEmbedding.id,fun _ _ s f t _ => p.product s f t⟩,Function.surjective_id⟩
  obtain ⟨T⟩ := initialStage hp
  let U := v ⁻¹' interior (range v)
  have patch : Reorder.Germs.Patch Z R.W v U := by
    refine ⟨ev,isOpen_interior.preimage ev.continuous,?_,?_⟩
    · unfold U
      rw [image_preimage_eq_of_subset interior_subset]
      exact isOpen_interior
    intro z _ n s f t _
    exact (p.product s f t).symm.trans (sm _ n s f t rfl)
  have bottom : v ∘ T.F.map = R.incoming.map := by
    rw [T.base]
    exact funext st
  have inc : range T.F.map ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (by
      change range v ∈ 𝓝 ((v ∘ T.F.map) x)
      rw [bottom]; exact near x)
  obtain ⟨D,b,o,eo,el,er,pl⟩ := enlarge (P := T.cob) cut patch inc bottom
  have eb := embeddingPlots (A := Z) (B := D.W) b.right
  have base (x : M.X) : b.j (x,(0:I)) = b.i (L.outgoing.map x) := by
    have h := (b.link x).symm
    change b.j (T.F.map x) = _ at h
    rw [T.base] at h
    exact h
  have top (z : M.X × I) : b.j z ∈ boundary D.W.smooth ↔ z.2 = 1 := by
    rw [endsRange,← b.top,← b.base]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · obtain ⟨y,hy,_⟩ := (b.meet _ _).mp hx
        exact (disjoint_left.mp (sepMaps L) (mem_range_self x) ⟨_,hy⟩).elim
      · have e : T.G.map x = z := eb.1.injective hx
        have bd : z ∈ boundary p.S := e ▸ (T.G.incl x).property
        rw [p.bd] at bd
        rcases bd with ⟨w,hw⟩|⟨w,hw⟩
        · have eq : T.F.map w = T.G.map x := by rw [T.base,e]; exact hw
          exact (disjoint_left.mp (sepMaps T.cob) (mem_range_self w) ⟨x,eq.symm⟩).elim
        exact congrArg Prod.snd hw.symm
    · intro hz
      have bd : z ∈ boundary p.S := by
        rw [p.bd]
        exact Or.inr ⟨z.1,Prod.ext rfl hz.symm⟩
      change z ∈ boundary T.cob.W.smooth at bd
      rw [endsRange] at bd
      rcases bd with ⟨x,hx⟩|⟨x,hx⟩
      · change T.F.map x = z at hx
        rw [T.base] at hx
        exact (zero_ne_one ((congrArg Prod.snd hx).trans hz)).elim
      exact Or.inr ⟨x,congrArg b.j hx⟩
  let S : HandleData.Layer L.W D.W M := {
    old := b.i
    oldEmb := b.left
    foot := L.outgoing.incl
    clopen := L.outgoing.components
    footEmb := ⟨(faceParam L.outgoing).sm,(faceParam L.outgoing).inj,
      (faceParam L.outgoing).imm,(faceEmb L.outgoing).toHomeomorph,fun _ => rfl⟩
    strip := b.j
    stripEmb := eb.1
    product := fun _ n s f t _ => (p.product s f t).trans (eb.2 _ n s f t rfl)
    bottom := base
    meet := by
      intro z
      constructor
      · rintro ⟨x,eq⟩
        obtain ⟨y,_,hy⟩ := (b.meet _ _).mp eq
        change T.F.map y = z at hy
        rw [T.base] at hy
        exact congrArg Prod.snd hy.symm
      · intro e
        exact ⟨_,(base z.1).symm.trans (congrArg b.j (Prod.ext rfl e.symm))⟩
    cover := (union_comm _ _).trans b.cover
    top := top }
  refine ⟨D.W,S,o,eo,el,er,pl,?_,signedExistence S⟩
  intro x
  change b.i (L.incoming.map x) ∈ boundary D.W.smooth
  rw [show b.i (L.incoming.map x) = D.incoming.map x from congrFun b.base x]
  exact (D.incoming.incl x).property


/-- Negative signed time defines a collar in the earlier child itself.
Its germ has the same signed coordinate as the later product. -/
theorem negative {Y : Body.{0} (d+1)} (S : HandleData.Layer L.W Y M) (b : Signed S)
    (lo : ∀ x, S.old (L.incoming.map x) ∈ boundary Y.smooth)
    (link : ∀ x, S.strip (x,0) = S.old (L.outgoing.map x)) :
    ∃ c : Collar M.smooth L.W L.outgoing.map, c.width = b.r ∧
      ∀ (p : M.X × Ico (0:ℝ) c.width) (q : Band M b.r), p.1 = q.1 → p.2.val = -q.2.val → S.old (c.j p) = b.j q := by
  obtain ⟨eo,po⟩ := embeddingPlots (A := L.W) (B := Y) S.oldEmb
  let m : Ico (0:ℝ) b.r → Ioc (-b.r) (1:ℝ) :=
    fun t => ⟨-t.val,neg_lt_neg t.property.2,(neg_nonpos.mpr t.property.1).trans zero_le_one⟩
  have em : IsEmbedding m := by
    have h : (fun t : Ioc (-b.r) (1:ℝ) => -t.val) ∘ m = Subtype.val :=
      funext fun t => neg_neg t.val
    exact IsEmbedding.of_comp (by unfold m; fun_prop)
      (continuous_subtype_val.neg) (by erw [h]; exact .subtypeVal)
  let j := Prod.map (id : M.X → M.X) m
  have ej : IsEmbedding j := IsEmbedding.id.prodMap em
  choose v hv using fun p => (b.old_iff (j p)).mpr (neg_nonpos.mpr p.2.property.1)
  have eq : S.old ∘ v = b.j ∘ j := funext hv
  have ev : IsEmbedding v := eo.of_comp_iff.mp (eq.symm ▸ b.prod.1.isEmbedding.comp ej)
  have im : range v = S.old ⁻¹' range b.j := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(hv p).symm⟩
    · rintro ⟨p,hp⟩
      have np := (b.old_iff p).mp ⟨x,hp.symm⟩
      let q : M.X × Ico (0:ℝ) b.r :=
        (p.1,⟨-p.2.val,neg_nonneg.mpr np,neg_lt.mp p.2.property.1⟩)
      have e : j q = p := Prod.ext rfl (Subtype.ext (neg_neg _))
      exact ⟨q,eo.injective ((hv q).trans ((congrArg b.j e).trans hp))⟩
  have zero (x) : v (x,⟨0,le_rfl,b.pos⟩) = L.outgoing.map x := by
    apply eo.injective
    rw [hv,← link,← b.agree]
    exact congrArg b.j (Prod.ext rfl (Subtype.ext neg_zero))
  have bd (p) : v p ∈ boundary L.W.smooth ↔ p.2.val = 0 := by
    constructor
    · rw [endsRange]
      rintro (⟨x,hx⟩|⟨x,hx⟩)
      · have h := lo x
        rw [hx,hv] at h
        exact (b.interior _ ((neg_nonpos.mpr p.2.property.1).trans_lt zero_lt_one) h).elim
      · exact congrArg (fun t => t.2.val) (ev.injective (hx.symm.trans (zero x).symm))
    · intro e
      have h : p = (p.1,⟨0,le_rfl,b.pos⟩) := Prod.ext rfl (Subtype.ext e)
      rw [h,zero]
      exact (L.outgoing.incl p.1).property
  have reg (p) : matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts L.W.smooth) v p := by
    intro n s f x _
    have h := po _ n s (v ∘ f) x rfl
    rw [← Function.comp_assoc,eq] at h
    refine Iff.trans ?_ ((b.prod.2 _ n s (j ∘ f) x rfl).trans h.symm)
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨U,o,a,g,hg,eg⟩
      exact ⟨U,o,a,fun z => -g z,hg.neg,eg.mono fun _ e => congrArg Neg.neg e⟩
    · rintro ⟨U,o,a,g,hg,eg⟩
      exact ⟨U,o,a,fun z => -g z,hg.neg,eg.mono fun _ e =>
        (congrArg Neg.neg e).trans (neg_neg _)⟩
  refine ⟨⟨b.r,b.pos,v,zero,bd,⟨ev,by rw [im]; exact b.prod.1.isOpen_range.preimage eo.continuous⟩,
    reg⟩,rfl,?_⟩
  intro p q x t
  exact (hv p).trans (congrArg b.j (Prod.ext x (Subtype.ext (by
    change -p.2.val = q.2.val
    rw [t,neg_neg]))))


variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)

/-- A single signed product across the given cut. Only the earlier
placement changes, by a diffeomorphism fixing the lower end and the
central parts of the disks. Positive times use the actual later collar. -/
theorem matched :
    ∃ (φ : L.W.X → L.W.X) (r δ : ℝ) (j : Band M r → W.X),
      IsDiffeomorphism L.W.smooth L.W.smooth φ ∧
      EqOn φ id (range L.outgoing.map) ∧
      Disjoint (closure {z | φ z ≠ z})
        (range L.incoming.map ∪ (E.e ∘ cut.i) ⁻¹' D.centers) ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ r ∧ IsEmbedding j ∧
      (∀ (p : Band M r), p.2.val ≤ 0 → matchesAt (pair (charts M.smooth) (ambient Subtype.val))
        (tests (patches W.smooth.smoothStructure.val)) j p) ∧
      (∀ (p : Band M r) (t : I) (a : ↥G.H.start.base), p.2.val = t.val →
        a.val = E.e (cut.j (R.incoming.map p.1)) → j p = G.H.start.map (a,t)) ∧
      (∀ (p : Band M r) (t : I) (a : ↥D.H.finish.base) z, p.2.val = -t.val → t.val < δ →
        a.val = E.e (cut.i (L.outgoing.map p.1)) →
        E.e (cut.i z) = D.H.finish.map (a,t) → j p = E.e (cut.i (φ z))) := by
  have start := G.H.bottom
  rw [G.low,G.region] at start
  obtain ⟨v,ev,st,near,sm,coord⟩ := EndCollar.full (E.restrict cut.right) R.incoming
    G.H.start start G.marked.2.2.2.2.1 G.incoming
  obtain ⟨Y,S,o,eo,old,strip,pl,lo,⟨b⟩⟩ := adjoin cut v ev st near sm
  have link (x) : S.strip (x,0) = S.old (L.outgoing.map x) := by
    apply eo.injective
    rw [← Function.comp_apply (f := o) (g := S.strip),strip,
      ← Function.comp_apply (f := o) (g := S.old),old,Function.comp_apply,st]
    exact (cut.link x).symm
  obtain ⟨c,ec,neg⟩ := negative S b lo link
  obtain ⟨O,P,_,op,oi,pi,dis,cent⟩ := D.safeNeighborhoods
  obtain ⟨φ,δ,diff,supp,fix,pos,one,sc,align⟩ := D.alignFinish c P op pi
  refine ⟨φ,b.r,δ,E.e ∘ o ∘ b.j,diff,fix,?_,pos,one,sc.trans_eq ec,
    E.emb.comp (eo.comp b.prod.1.isEmbedding),?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro z hz (zi|zc)
    · exact disjoint_left.mp dis (subset_closure (oi zi)) (subset_closure (supp hz))
    exact disjoint_left.mp cent (.inr (subset_closure (supp hz))) zc
  · intro p hp n s f x eq
    obtain ⟨w,ew⟩ := (b.old_iff p).mpr hp
    exact (b.prod.2 p n s f x eq).trans ((pl w n s (b.j ∘ f) x
      ((congrArg b.j eq).trans ew.symm)).trans (E.plots _ n s (o ∘ b.j ∘ f) x rfl))
  · intro p t a et ea
    have h : b.j p = S.strip (p.1,t) := by
      refine Eq.trans ?_ (b.agree p.1 t)
      exact congrArg b.j (Prod.ext rfl (Subtype.ext et))
    change E.e (o (b.j p)) = _
    rw [h,← Function.comp_apply (f := o) (g := S.strip),strip]
    exact coord _ _ _ ea
  · intro p t a z et lt ea ez
    let s : Ico (0:ℝ) c.width := ⟨t.val,t.property.1,lt.trans_le sc⟩
    have h := align p.1 t s a z rfl lt ea ez
    have e : S.old (φ z) = b.j p := by
      rw [h]
      exact neg (p.1,s) p rfl (by change t.val = _; rw [et,neg_neg])
    change E.e (o (b.j p)) = _
    rw [← e,← Function.comp_apply (f := o) (g := S.old),old]

end CutStrip

namespace Absorption
open Real
open scoped ContDiff
open private smoothFiberInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntervalCompress

/-- Signed time is scaled so the added exterior has length one. A weight
of one carries the old end to the far end of that exterior. -/
def advance (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + smoothTransition p.1 * smoothTransition (2 * (p.2 + b) / b)

variable {b : ℝ}

theorem advance_smooth (b : ℝ) : ContDiff ℝ ∞ (advance b) := by
  unfold advance
  exact contDiff_snd.add ((smoothTransition.contDiff.comp contDiff_fst).mul
    (smoothTransition.contDiff.comp (by fun_prop)))

theorem advance_fixed (hb : 0 < b) (w t : ℝ) (h : w ≤ 0 ∨ t ≤ -b) :
    advance b (w,t) = t := by
  rcases h with hw|ht
  · simp [advance,smoothTransition.zero_of_nonpos hw]
  have e := smoothTransition.zero_of_nonpos
    (show 2 * (t + b) / b ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  simp [advance,e]

theorem advance_end (hb : 0 < b) (w t : ℝ) (ht : -b/2 ≤ t) :
    advance b (w,t) = t + smoothTransition w := by
  have e := smoothTransition.one_of_one_le
    (show 1 ≤ 2 * (t + b) / b from (one_le_div hb).mpr (by linarith))
  simp [advance,e]

theorem advance_zero (hb : 0 < b) (w : ℝ) :
    advance b (w,0) = smoothTransition w := by
  rw [advance_end hb _ _ (by linarith),zero_add]

theorem advance_deriv (hb : 0 < b) (w t : ℝ) :
    0 < deriv (fun x => advance b (w,x)) t := by
  let m : ℝ → ℝ := fun x => smoothTransition (2 * (x+b) / b)
  have cm : ContDiff ℝ ∞ m := smoothTransition.contDiff.comp (by fun_prop)
  have mono : Monotone m := fun _ _ le => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hb.le)
  have d := (hasDerivAt_id' t).add
    (((cm.differentiable (by simp) t).hasDerivAt).const_mul (smoothTransition w))
  have eq : deriv (fun x => advance b (w,x)) t = 1 + smoothTransition w * deriv m t := d.deriv
  rw [eq]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (smoothTransition.nonneg _) mono.deriv_nonneg)

theorem advance_mono (hb : 0 < b) (w : ℝ) : StrictMono (fun t => advance b (w,t)) :=
  strictMono_of_deriv_pos (advance_deriv hb w)

theorem advance_inverse (hb : 0 < b) :
    ∃ j : ℝ × ℝ → ℝ, ContDiff ℝ ∞ j ∧
      ∀ w t, j (w,advance b (w,t)) = t ∧ advance b (w,j (w,t)) = t := by
  have sur (w : ℝ) : Function.Surjective (fun x => advance b (w,x)) := by
    intro t
    have c : Continuous (fun x => advance b (w,x)) :=
      (advance_smooth b).continuous.comp (continuous_const.prodMk continuous_id)
    have hi : t ≤ advance b (w,t) := le_add_of_nonneg_right
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    have lo : advance b (w,t-1) ≤ t := by
      have h := (mul_le_of_le_one_right (smoothTransition.nonneg w)
        (smoothTransition.le_one (2 * (t-1+b) / b))).trans (smoothTransition.le_one w)
      change t-1 + _ ≤ t
      linarith
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show t-1 ≤ t by linarith) c.continuousOn
      (show t ∈ Icc (advance b (w,t-1)) (advance b (w,t)) from ⟨lo,hi⟩)
    exact ⟨x,hx⟩
  let j : ℝ × ℝ → ℝ := fun p => (sur p.1 p.2).choose
  have right (w t) : advance b (w,j (w,t)) = t := (sur w t).choose_spec
  have left (w t) : j (w,advance b (w,t)) = t := (advance_mono hb w).injective (right _ _)
  exact ⟨j,smoothFiberInverse _ _ (advance_smooth b) (advance_deriv hb) left right,
    fun w t => ⟨left w t,right w t⟩⟩

/-- Paste two compact embedded pieces when the two parametrizations
identify precisely the same pairs along the interface. -/
theorem paste {P Q Y X : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace Y] [TopologicalSpace X] [CompactSpace P] [CompactSpace Q]
    [CompactSpace Y] [T2Space Y] [T2Space X]
    {i : P → Y} {j : Q → Y} {u : P → X} {v : Q → X}
    (ei : IsEmbedding i) (ej : IsEmbedding j) (eu : IsEmbedding u) (ev : IsEmbedding v)
    (cover : range i ∪ range j = univ) (over : ∀ p q, i p = j q ↔ u p = v q) :
    ∃ f : Y → X, IsEmbedding f ∧ (∀ p, f (i p) = u p) ∧ (∀ q, f (j q) = v q) := by
  let a := Sum.elim i j
  let c := Sum.elim u v
  have ca : Continuous a := continuous_sum_dom.mpr ⟨ei.continuous,ej.continuous⟩
  have cc : Continuous c := continuous_sum_dom.mpr ⟨eu.continuous,ev.continuous⟩
  have sur : Function.Surjective a := by
    intro y
    rcases (show y ∈ range i ∪ range j by rw [cover]; trivial) with ⟨p,h⟩|⟨q,h⟩
    · exact ⟨.inl p,h⟩
    · exact ⟨.inr q,h⟩
  have rel (p q) : a p = a q ↔ c p = c q := by
    cases p <;> cases q
    · exact ei.injective.eq_iff.trans eu.injective.eq_iff.symm
    · exact over _ _
    · exact eq_comm.trans ((over _ _).trans eq_comm)
    · exact ej.injective.eq_iff.trans ev.injective.eq_iff.symm
  choose r hr using (show Function.Surjective a from sur)
  let f := c ∘ r
  have e (p) : f (a p) = c p := (rel _ _).mp (hr _)
  have cf := (ca.isClosedMap.isQuotientMap ca sur).continuous_iff.mpr
    (show Continuous (f ∘ a) by rw [show f ∘ a = c from funext e]; exact cc)
  refine ⟨f,(cf.isClosedEmbedding ?_).isEmbedding,fun p => e (.inl p),fun q => e (.inr q)⟩
  intro y z h
  exact (hr y).symm.trans (((rel _ _).mpr h).trans (hr z))

section Time
variable {a : ℝ} (ha : 0 < a)
abbrev Time (a : ℝ) := Icc (-a) (1:ℝ)
def before (t : I) : Time a :=
  ⟨-a*t.val,by constructor <;> nlinarith [t.property.1,t.property.2]⟩
def after (t : I) : Time a :=
  ⟨t.val,(neg_nonpos.mpr ha.le).trans t.property.1,t.property.2⟩

theorem before_injective : Function.Injective (before ha) := by
  intro t u h
  exact Subtype.ext (mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') (congrArg Subtype.val h))

theorem before_eq_after (t u : I) : before ha t = after ha u ↔ t = 0 ∧ u = 0 := by
  constructor
  · intro e
    have h : -a*t.val = u.val := congrArg Subtype.val e
    have z := le_antisymm (h.symm.le.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) t.property.1)) u.property.1
    exact ⟨Subtype.ext ((mul_eq_zero.mp (h.trans z)).resolve_left (neg_ne_zero.mpr ha.ne')),
      Subtype.ext z⟩
  · rintro ⟨rfl,rfl⟩
    exact Subtype.ext (mul_zero _)

theorem splitTime (s : Time a) : (∃ t, before ha t = s) ∨ (∃ t, after ha t = s) := by
  rcases le_total s.val 0 with h|h
  · left
    refine ⟨⟨-s.val/a,div_nonneg (neg_nonneg.mpr h) ha.le,
      (div_le_one ha).mpr (by linarith [s.property.1])⟩,Subtype.ext ?_⟩
    change -a * (-s.val / a) = s.val
    field_simp
  · exact Or.inr ⟨⟨s.val,h,s.property.2⟩,rfl⟩

variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]

structure BandMap (ha : 0 < a) (old ext : Z × I → X) where
  map : Z × Time a → X
  emb : IsEmbedding map
  left : ∀ y t, map (y,before ha t) = old (y,t)
  right : ∀ y t, map (y,after ha t) = ext (y,t)

theorem bandMap [CompactSpace Z] [T2Space Z] [T2Space X]
    {old ext : Z × I → X} (eo : IsEmbedding old) (ee : IsEmbedding ext)
    (meet : ∀ p q, old p = ext q ↔ p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 0) :
    Nonempty (BandMap ha old ext) := by
  have eb : IsEmbedding (before ha) :=
    ((show Continuous (before ha) by unfold before; fun_prop).isClosedEmbedding
      (before_injective ha)).isEmbedding
  have ea : IsEmbedding (after ha) := IsEmbedding.subtypeVal.of_comp_iff.mp
    (show IsEmbedding (Subtype.val : I → ℝ) from .subtypeVal)
  have cov : range (Prod.map (id : Z → Z) (before ha)) ∪
      range (Prod.map (id : Z → Z) (after ha)) = univ := by
    apply eq_univ_of_forall
    rintro ⟨z,s⟩
    rcases splitTime ha s with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact Or.inl ⟨(z,t),rfl⟩
    · exact Or.inr ⟨(z,t),rfl⟩
  have link (p q : Z × I) :
      Prod.map id (before ha) p = Prod.map id (after ha) q ↔ old p = ext q := by
    rw [meet]
    exact Prod.ext_iff.trans (and_congr_right' (before_eq_after ha p.2 q.2))
  obtain ⟨j,e,l,r⟩ := paste (IsEmbedding.id.prodMap eb) (IsEmbedding.id.prodMap ea) eo ee cov link
  exact ⟨⟨j,e,fun z t => l (z,t),fun z t => r (z,t)⟩⟩

variable (hb : 0 < b) (ba : b ≤ a)
def movedTime (w : ℝ) (t : I) : Time a :=
  ⟨advance b (w,-a*t.val),by
    have l := (advance_mono hb w).monotone (show -a ≤ -a*t.val by
      nlinarith [t.property.2,ha])
    have u := (advance_mono hb w).monotone (show -a*t.val ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) t.property.1)
    change advance b (w,-a) ≤ _ at l
    rw [advance_fixed hb w _ (.inr (neg_le_neg ba))] at l
    change _ ≤ advance b (w,0) at u
    rw [advance_zero hb] at u
    exact ⟨l,u.trans (smoothTransition.le_one _)⟩⟩

theorem moved_injective (w : ℝ) : Function.Injective (movedTime ha hb ba w) := by
  intro t s e
  exact Subtype.ext (mul_left_cancel₀ (neg_ne_zero.mpr ha.ne')
    ((advance_mono hb w).injective (congrArg Subtype.val e)))

theorem moved_range (w : ℝ) (s : Time a) :
    s ∈ range (movedTime ha hb ba w) ↔ s.val ≤ smoothTransition w := by
  have e0 : (movedTime ha hb ba w 0).val = smoothTransition w := by
    change advance b (w,-a*0) = _
    rw [mul_zero,advance_zero hb]
  have e1 : (movedTime ha hb ba w 1).val = -a := by
    change advance b (w,-a*1) = _
    rw [mul_one,advance_fixed hb _ _ (.inr (neg_le_neg ba))]
  constructor
  · rintro ⟨t,rfl⟩
    rw [← e0]
    exact (advance_mono hb w).monotone (mul_le_mul_of_nonpos_left t.property.1
      (neg_nonpos.mpr ha.le))
  · intro h
    have c : Continuous (fun t : I => (movedTime ha hb ba w t).val) :=
      (advance_smooth b).continuous.comp (continuous_const.prodMk
        (continuous_const.mul continuous_subtype_val))
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:I) ≤ 1 from zero_le_one)
      c.continuousOn (show s.val ∈ Icc (movedTime ha hb ba w 1).val
        (movedTime ha hb ba w 0).val by rw [e0,e1]; exact ⟨s.property.1,h⟩)
    exact ⟨t,Subtype.ext ht⟩

end Time

section Push
variable {Z Y X : Type} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
  {a : ℝ} {ha : 0 < a} {hb : 0 < b} {ba : b ≤ a}
  {e : Y → X} {c : Z × I → Y} {k : Z × I → X}
  {w : Z → ℝ}

/-- A collar extension in a prescribed family of exterior fibers. The
old body meets the added product exactly at the marked initial slice. -/
structure Push (ha : 0 < a) (hb : 0 < b) (ba : b ≤ a)
    (e : Y → X) (c : Z × I → Y) (k : Z × I → X) (w : Z → ℝ) where
  band : BandMap ha (e ∘ c) k
  map : Y → X
  emb : IsEmbedding map
  slide : ∀ z t, map (c (z,t)) = band.map (z,movedTime ha hb ba (w z) t)
  fixed : ∀ y ∉ range c, map y = e y
  image : range map = range e ∪ k '' {p | p.2.val ≤ smoothTransition (w p.1)}

namespace Push
variable (F : Push ha hb ba e c k w)

theorem outside (z : Z) (t : I) (h : w z ≤ 0 ∨ b ≤ a*t.val) :
    F.map (c (z,t)) = e (c (z,t)) := by
  rw [F.slide,show movedTime ha hb ba (w z) t = before ha t from
    Subtype.ext (advance_fixed hb _ _ (h.imp_right fun ht => by linarith))]
  exact F.band.left _ _

theorem reaches (z : Z) (t : I) (h : (smoothTransition (w z)) = t.val) :
    F.map (c (z,0)) = k (z,t) := by
  have eq : movedTime ha hb ba (w z) 0 = after ha t := by
    apply Subtype.ext
    change advance b (w z,-a*0) = t.val
    rw [mul_zero,advance_zero hb,h]
  rw [F.slide,eq,F.band.right]

theorem full (z : Z) (h : 1 ≤ w z) : F.map (c (z,0)) = k (z,1) :=
  F.reaches z 1 (smoothTransition.one_of_one_le h)

theorem support : {y | F.map y ≠ e y} ⊆ c '' {p | 0 < w p.1 ∧ a*p.2.val < b} := by
  intro y hy
  by_cases h : y ∈ range c
  · obtain ⟨⟨z,t⟩,rfl⟩ := h
    exact ⟨(z,t),⟨lt_of_not_ge fun h => hy (F.outside z t (.inl h)),
      lt_of_not_ge fun h => hy (F.outside z t (.inr h))⟩,rfl⟩
  exact (hy (F.fixed y h)).elim

end Push

theorem push [CompactSpace Z] [T2Space Z] [CompactSpace Y] [T2Space Y] [T2Space X]
    (ha : 0 < a) (hb : 0 < b) (ba : b ≤ a)
    (ee : IsEmbedding e) (ec : IsEmbedding c) (ek : IsEmbedding k)
    (link : ∀ y z t, e y = k (z,t) ↔ y = c (z,0) ∧ t = 0)
    (cw : Continuous w)
    (op : IsOpen (c '' {p | 0 < w p.1 ∧ a*p.2.val < b})) :
    Nonempty (Push ha hb ba e c k w) := by
  let A : Set (Z × I) := {p | 0 < w p.1 ∧ a*p.2.val < b}
  let D := (c '' A)ᶜ
  let := isCompact_iff_compactSpace.mp op.isClosed_compl.isCompact
  have meet (p q : Z × I) : (e ∘ c) p = k q ↔ p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 0 := by
    rw [Function.comp_apply,link,ec.injective.eq_iff,Prod.ext_iff,and_assoc]
  obtain ⟨J⟩ := bandMap ha (ee.comp ec) ek meet
  let H : Z × I → Z × Time a := fun p => (p.1,movedTime ha hb ba (w p.1) p.2)
  have eh : IsEmbedding H := by
    have ch : Continuous H := continuous_fst.prodMk
      (((advance_smooth b).continuous.comp ((cw.comp continuous_fst).prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)
    apply (ch.isClosedEmbedding _).isEmbedding
    rintro ⟨z,t⟩ ⟨y,s⟩ eq
    have ezy : z = y := congrArg Prod.fst eq
    subst y
    exact Prod.ext rfl (moved_injective ha hb ba (w z) (congrArg Prod.snd eq))
  let move := J.map ∘ H
  have em : IsEmbedding move := J.emb.comp eh
  have stay (z t) (h : c (z,t) ∈ D) : move (z,t) = e (c (z,t)) := by
    have off : w z ≤ 0 ∨ -a*t.val ≤ -b := by
      by_contra! hn
      exact h ⟨(z,t),⟨hn.1,by change a*t.val < b; linarith [hn.2]⟩,rfl⟩
    have eq : movedTime ha hb ba (w z) t = before ha t :=
      Subtype.ext (advance_fixed hb _ _ off)
    change J.map (z,movedTime ha hb ba (w z) t) = _
    rw [eq,J.left]; rfl
  have matchOld (p : Z × I) (q : D) :
      c p = q.val ↔ move p = (e ∘ Subtype.val) q := by
    constructor
    · intro ep
      rw [Function.comp_apply,← ep]
      exact stay _ _ (ep.symm ▸ q.property)
    intro ep
    obtain ⟨z,t⟩ := p
    rcases splitTime ha (movedTime ha hb ba (w z) t) with ⟨s,hs⟩|⟨s,hs⟩
    · have eq : move (z,t) = e (c (z,s)) := by
        change J.map (z,movedTime ha hb ba (w z) t) = _
        rw [← hs,J.left]; rfl
      have eq' : c (z,s) = q.val := ee.injective (eq.symm.trans ep)
      have hz := stay z s (eq'.symm ▸ q.property)
      exact (congrArg c (em.injective (eq.trans hz.symm))).trans eq'
    · have eq : move (z,t) = k (z,s) := by
        change J.map (z,movedTime ha hb ba (w z) t) = _
        rw [← hs,J.right]
      obtain ⟨eq',_⟩ := (link q.val z s).mp (ep.symm.trans eq)
      have hz := stay z 0 (eq' ▸ q.property)
      exact (congrArg c (em.injective (ep.trans ((congrArg e eq').trans hz.symm)))).trans eq'.symm
  have cov : range c ∪ range (Subtype.val : D → Y) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ range c
    · exact .inl hy
    exact .inr ⟨⟨y,fun h => hy (image_subset_range c A h)⟩,rfl⟩
  obtain ⟨f,ef,left,right⟩ := paste ec IsEmbedding.subtypeVal em
    (ee.comp IsEmbedding.subtypeVal) cov matchOld
  have fixed (y) (hy : y ∉ range c) : f y = e y :=
    right ⟨y,fun h => hy (image_subset_range c A h)⟩
  have reach (z : Z) (s : Time a) (h : s.val ≤ smoothTransition (w z)) :
      J.map (z,s) ∈ range f := by
    obtain ⟨t,rfl⟩ := (moved_range ha hb ba (w z) s).mpr h
    exact ⟨_,left (z,t)⟩
  refine ⟨⟨J,f,ef,fun z t => left (z,t),fixed,?_⟩⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    by_cases hy : y ∈ range c
    · obtain ⟨⟨z,t⟩,rfl⟩ := hy
      rw [left]
      change J.map (z,movedTime ha hb ba (w z) t) ∈ _
      rcases splitTime ha (movedTime ha hb ba (w z) t) with ⟨s,hs⟩|⟨s,hs⟩
      · rw [← hs,J.left]; exact .inl ⟨_,rfl⟩
      · rw [← hs,J.right]
        exact .inr ⟨(z,s),(moved_range ha hb ba (w z) (after ha s)).mp ⟨t,hs.symm⟩,rfl⟩
    exact .inl ⟨y,(fixed _ hy).symm⟩
  · rintro _ (⟨y,rfl⟩|⟨⟨z,t⟩,ht,rfl⟩)
    · by_cases hy : y ∈ range c
      · obtain ⟨⟨z,t⟩,rfl⟩ := hy
        have h := reach z (before ha t) ((mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ha.le) t.property.1).trans (smoothTransition.nonneg _))
        rw [J.left] at h
        exact h
      exact ⟨y,fixed _ hy⟩
    · have h := reach z (after ha t) ht
      rw [J.right] at h
      exact h
end Push

section Local
variable {Z Y X : Type} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
  [CompactSpace Z] [T2Space Z] [CompactSpace Y] [T2Space Y] [T2Space X]

/-- A uniform initial subinterval stays inside an arbitrary neighborhood
of the base and is contained in the interior of the closed collar. -/
theorem room {m : Z × I → Y} (em : IsEmbedding m)
    (near : ∀ z, range m ∈ 𝓝 (m (z,0))) {O : Set Y} (op : IsOpen O)
    (sub : ∀ z, m (z,0) ∈ O) (δ : ℝ) (hd : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧ ρ < 1 ∧
      ∀ z (t : I), t.val ≤ ρ → m (z,t) ∈ O ∩ interior (range m) := by
  have base : univ ×ˢ ({0} : Set I) ⊆ m ⁻¹' (O ∩ interior (range m)) := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact ⟨sub z,mem_interior_iff_mem_nhds.mpr (near z)⟩
  obtain ⟨u,v,_,ov,bu,bv,sub'⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton ((op.inter isOpen_interior).preimage em.continuous) base
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (bv (mem_singleton (0:I))))
  obtain ⟨ρ,hρ,lt⟩ := exists_between (lt_min hd (lt_min zero_lt_one hr))
  obtain ⟨sd,s1,sr⟩ := (lt_min_iff.mp lt).imp_right lt_min_iff.mp
  refine ⟨ρ,hρ,sd,s1,?_⟩
  intro z t ht
  apply sub'
  refine ⟨bu (mem_univ _),ball ?_⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
  change |t.val - 0| < r
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact ht.trans_lt sr

theorem openCollar {m : Z × I → Y} (em : IsEmbedding m)
    {D : Set (Z × I)} (o : IsOpen D) (sub : m '' D ⊆ interior (range m)) :
    IsOpen (m '' D) := by
  obtain ⟨c,oc,eq⟩ := em.isInducing.image_eq_isOpen_inter_range o
  rw [eq] at sub ⊢
  rw [show c ∩ range m = c ∩ interior (range m) from
    Subset.antisymm (fun _ h => ⟨h.1,sub h⟩) (inter_subset_inter_right _ interior_subset)]
  exact oc.inter isOpen_interior

/-- The closure of the change stays in the prescribed open set, in
the interior of the restricted product chart, and at small old time. -/
theorem localized {Q : Set Z} (cq : IsCompact Q)
    {e : Y → X} {m : Z × I → Y} {k : ↥Q × I → X}
    (ee : IsEmbedding e) (em : IsEmbedding m) (ek : IsEmbedding k)
    (link : ∀ y (z : ↥Q) t, e y = k (z,t) ↔ y = m (z.val,0) ∧ t = 0)
    (near : ∀ z, range m ∈ 𝓝 (m (z,0))) {O : Set Y} (op : IsOpen O)
    (sub : ∀ z, m (z,0) ∈ O)
    {w : Z → ℝ} (cw : Continuous w) (sw : tsupport w ⊆ interior Q)
    {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ (b : ℝ) (hb : 0 < b) (ba : b ≤ a)
      (F : Push ha hb ba e (m ∘ Prod.map (Subtype.val : Q → Z) id) k (w ∘ Subtype.val)),
      b < a*δ ∧ ∀ y ∈ closure {y | F.map y ≠ e y},
        y ∈ O ∧ range (m ∘ Prod.map (Subtype.val : Q → Z) (id : I → I)) ∈ 𝓝 y ∧
        ∃ (z : ↥Q) (t : I), m (z.val,t) = y ∧ t.val < δ ∧ z.val ∈ interior Q := by
  let := isCompact_iff_compactSpace.mp cq
  obtain ⟨ρ,hρ,sd,s1,h⟩ := room em near op sub δ hd
  let b := a*ρ
  have hb : 0 < b := mul_pos ha hρ
  have ba : b ≤ a := mul_le_of_le_one_right ha.le s1.le
  let c := m ∘ Prod.map (Subtype.val : Q → Z) (id : I → I)
  have ec : IsEmbedding c := em.comp (IsEmbedding.subtypeVal.prodMap .id)
  let D : Set (Z × I) := {p | 0 < w p.1 ∧ p.2.val < ρ}
  have od : IsOpen D := (isOpen_lt continuous_const (cw.comp continuous_fst)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have eq : c '' {p | 0 < (w ∘ Subtype.val) p.1 ∧ a*p.2.val < b} = m '' D := by
    ext y
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      exact ⟨(z.val,t),⟨hz,(mul_lt_mul_iff_right₀ ha).mp ht⟩,rfl⟩
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have zq : z ∈ Q := interior_subset (sw (subset_closure (show z ∈ Function.support w from hz.ne')))
      exact ⟨(⟨z,zq⟩,t),⟨hz,mul_lt_mul_of_pos_left ht ha⟩,rfl⟩
  have open' : IsOpen (m '' D) := by
    apply openCollar em od
    rintro _ ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
    exact (h z t ht.le).2
  obtain ⟨F⟩ := push ha hb ba ee ec ek link (cw.comp continuous_subtype_val)
    (eq.symm ▸ open')
  refine ⟨b,hb,ba,F,mul_lt_mul_of_pos_left sd ha,?_⟩
  let K : Set (Z × I) := {p | p.1 ∈ tsupport w ∧ p.2.val ≤ ρ}
  have ck : IsClosed K := (isClosed_closure.preimage continuous_fst).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have sk : closure {y | F.map y ≠ e y} ⊆ m '' K := by
    apply closure_minimal _ (ck.isCompact.image em.continuous).isClosed
    apply F.support.trans
    rw [eq]
    exact image_mono fun p hp => ⟨subset_closure (show p.1 ∈ Function.support w from hp.1.ne'),hp.2.le⟩
  intro y hy
  obtain ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩ := sk hy
  have zq := sw hz
  refine ⟨(h z t ht).1,?_,⟨z,interior_subset zq⟩,t,rfl,ht.trans_lt sd,zq⟩
  have mem := em.image_mem_nhdsWithin (x := (z,t))
    ((isOpen_interior.preimage continuous_fst).mem_nhds (show (z,t).1 ∈ interior Q from zq))
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (h z t ht).2)] at mem
  apply Filter.mem_of_superset mem
  rintro _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨(⟨u,interior_subset hu⟩,v),rfl⟩
end Local

section Regularity
open Filter SmoothManifolds.ModelData
variable {n : ℕ} {s : Set (Euclidean n)} {x : s}

/-- Compose two real germs with a smooth function of both coordinates. -/
theorem realPair {u v : s → ℝ} (hu : ambient id s u x) (hv : ambient id s v x)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ambient id s (fun z => g (u z,v z)) x := by
  obtain ⟨U,o,h,f,df,ef⟩ := hu
  obtain ⟨V,p,k,j,dj,ej⟩ := hv
  refine ⟨U ∩ V,o.inter p,⟨h,k⟩,fun t => g (f t,j t),
    hg.comp_contDiffOn ((df.mono inter_subset_left).prodMk (dj.mono inter_subset_right)),?_⟩
  filter_upwards [ef,ej] with z e h
  exact congrArg g (Prod.ext e h)

theorem realScale {u : s → ℝ} (h : ambient id s u x) (a : ℝ) :
    ambient id s (fun z => a*u z) x := by
  obtain ⟨U,o,m,g,dg,eg⟩ := h
  exact ⟨U,o,m,fun t => a*g t,contDiffOn_const.mul dg,
    eg.mono fun _ e => congrArg (a * ·) e⟩

theorem movedPlots {a : ℝ} (ha : 0 < a) (hb : 0 < b) (ba : b ≤ a)
    {u : s → ℝ} (hu : ambient id s u x) (t : s → I) :
    ambient Subtype.val s t x ↔
      ambient Subtype.val s (fun z => movedTime ha hb ba (u z) (t z)) x := by
  constructor
  · intro h
    exact realPair hu (realScale (u := Subtype.val ∘ t) h (-a)) (advance_smooth b)
  · intro h
    obtain ⟨j,hj,eq⟩ := advance_inverse hb
    have back := realPair hu
      (v := fun z => advance b (u z,-a*(t z).val)) h hj
    have e : (fun z => j (u z,advance b (u z,-a*(t z).val))) =
        (fun z => -a*(t z).val) := funext fun _ => (eq _ _).1
    rw [e] at back
    have r := realScale back (-a)⁻¹
    simp only [inv_mul_cancel_left₀ (neg_ne_zero.mpr ha.ne')] at r
    exact r

variable {Y : Body.{0} (d+1)} {Z : Type} [TopologicalSpace Z]

/-- Verify a plot equivalence using a chart whose image is a neighborhood.
The lifted test map is only required to agree with the original as a germ. -/
theorem through {f : Y.X → W.X} (ef : IsEmbedding f)
    {y : Y.X} {c : Z → Y.X} {P : Plots Z} (near : range c ∈ 𝓝 y)
    (chart : ∀ z, c z = y → matchesAt P (charts Y.smooth) c z)
    (other : ∀ z, c z = y → matchesAt P (charts W.smooth) (f ∘ c) z) :
    matchesAt (charts Y.smooth) (charts W.smooth) f y := by
  intro n s g t eq
  by_cases cg : ContinuousAt g t
  · obtain ⟨z,hz⟩ := mem_of_mem_nhds near
    letI : Nonempty Z := ⟨z⟩
    let u := Function.invFun c ∘ g
    have e : c ∘ u =ᶠ[𝓝 t] g := by
      filter_upwards [cg.eventually (show ∀ᶠ a in 𝓝 (g t), a ∈ range c by rwa [eq])] with a ha
      exact Function.invFun_eq ha
    have he : c (u t) = y := e.eq_of_nhds.trans eq
    have a := chart _ he n s u t rfl
    have b' := other _ he n s u t rfl
    exact ⟨fun h => CollarComparison.charts_congr
        (b'.mp (a.mpr (CollarComparison.charts_congr h e.symm))) (e.fun_comp f),
      fun h => CollarComparison.charts_congr
        (a.mp (b'.mpr (CollarComparison.charts_congr h (e.fun_comp f).symm))) e⟩
  exact iff_of_false (fun h => cg h.1) (fun h => cg (ef.isInducing.continuousAt_iff.mpr h.1))

theorem Push.regular {a : ℝ} {ha : 0 < a} {hb : 0 < b} {ba : b ≤ a}
    {e : Y.X → W.X} {c : Z × I → Y.X} {k : Z × I → W.X} {w : Z → ℝ}
    (F : Push ha hb ba e c k w) {P : Plots Z}
    (ce : IsEmbedding e) (pe : ∀ y, matchesAt (charts Y.smooth) (charts W.smooth) e y)
    (pc : ∀ p, matchesAt (pair P (ambient Subtype.val)) (charts Y.smooth) c p)
    (pw : ∀ {n} (s : Set (Euclidean n)) (u : s → Z) t, P s u t → ambient id s (w ∘ u) t)
    (near : ∀ y ∈ closure {z | F.map z ≠ e z}, range c ∈ 𝓝 y)
    (band : ∀ p, c p ∈ closure {z | F.map z ≠ e z} →
      matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) F.band.map
        (p.1,movedTime ha hb ba (w p.1) p.2)) :
    ∀ y, matchesAt (charts Y.smooth) (charts W.smooth) F.map y := by
  intro y
  by_cases h : y ∈ closure {z | F.map z ≠ e z}
  · apply through F.emb (near y h) (fun z _ => pc z)
    intro p hp n s g t et
    let H : Z × I → Z × Time a := fun p => (p.1,movedTime ha hb ba (w p.1) p.2)
    have eq : F.map ∘ c = F.band.map ∘ H := funext fun p => F.slide p.1 p.2
    rw [eq]
    refine Iff.trans ?_ (band p (hp.symm ▸ h) n s (H ∘ g) t (congrArg H et))
    apply and_congr_right
    intro z
    exact movedPlots ha hb ba (pw _ _ _ z) (Prod.snd ∘ g)
  · have eq : F.map =ᶠ[𝓝 y] e := (isClosed_closure.isOpen_compl.eventually_mem h).mono
      fun _ a => Classical.byContradiction fun ne => a (subset_closure ne)
    intro n s g t gt
    refine (pe y n s g t gt).trans ?_
    rw [← gt] at eq
    exact ⟨fun he => CollarComparison.charts_congr he
        (eq.symm.comp_tendsto (ce.isInducing.continuousAt_iff.mpr he.1)),
      fun hm => CollarComparison.charts_congr hm
        (eq.comp_tendsto (F.emb.isInducing.continuousAt_iff.mpr hm.1))⟩

end Regularity

section BandRegular
open Filter SmoothManifolds.ModelData
variable {Z : Type} [TopologicalSpace Z] {P : Plots Z}
  {a : ℝ} {ha : 0 < a} {old ext : Z × I → W.X}
  (J : BandMap ha old ext)

/-- Transfer the smooth product test through a local linear change of time.
Only one germ is used, including when the point is an endpoint. -/
theorem BandMap.linear {T : Set ℝ} {v : ℝ} (hv : v ≠ 0)
    (g : Z × T → W.X) (p : Z × Time a)
    (pg : ∀ u : T, u.val = v*p.2.val →
      matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) g (p.1,u))
    (agree : ∀ᶠ t in 𝓝 p.2, ∃ u : T, u.val = v*t.val ∧ ∀ z, J.map (z,t) = g (z,u)) :
    matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) J.map p := by
  intro n s f x fx
  have cont (h : ambient Subtype.val s (Prod.snd ∘ f) x) :
      ContinuousAt (Prod.snd ∘ f) x :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont (f := Subtype.val ∘ Prod.snd ∘ f) h)
  by_cases cf : ContinuousAt (Prod.snd ∘ f) x
  · have ev : ∀ᶠ y in 𝓝 x, ∃ u : T, u.val = v*(f y).2.val ∧
        ∀ z, J.map (z,(f y).2) = g (z,u) := by
      rw [← fx] at agree
      exact cf.eventually agree
    obtain ⟨u0,_,_⟩ := ev.self_of_nhds
    have all (y : s) : ∃ u : T, (∃ r : T, r.val = v*(f y).2.val ∧
        ∀ z, J.map (z,(f y).2) = g (z,r)) →
        u.val = v*(f y).2.val ∧ ∀ z, J.map (z,(f y).2) = g (z,u) := by
      by_cases h : ∃ r : T, r.val = v*(f y).2.val ∧ ∀ z, J.map (z,(f y).2) = g (z,r)
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      exact ⟨u0,fun a => (h a).elim⟩
    choose u hu using all
    have he := ev.mono hu
    let r : s → Z × T := fun y => ((f y).1,u y)
    have eq : J.map ∘ f =ᶠ[𝓝 x] g ∘ r := he.mono fun y h => h.2 _
    have et : (u x).val = v*p.2.val := by rw [← fx]; exact he.self_of_nhds.1
    have er : r x = (p.1,u x) := Prod.ext (show (f x).1 = p.1 from congrArg Prod.fst fx) rfl
    refine Iff.trans ?_ ((pg _ et n s r x er).trans
      ⟨fun h => CollarComparison.charts_congr h eq.symm,fun h => CollarComparison.charts_congr h eq⟩)
    apply and_congr_right'
    constructor
    · intro h
      obtain ⟨U,o,m,k,dk,ek⟩ := realScale (u := Subtype.val ∘ Prod.snd ∘ f) h v
      exact ⟨U,o,m,k,dk,ek.trans (he.mono fun _ e => e.1.symm)⟩
    · intro h
      obtain ⟨U,o,m,k,dk,ek⟩ := realScale (u := Subtype.val ∘ u) h v⁻¹
      refine ⟨U,o,m,k,dk,ek.trans ?_⟩
      exact he.mono fun y e => (congrArg (v⁻¹ * ·) e.1).trans (inv_mul_cancel_left₀ hv _)
  · exact iff_of_false (fun h => cf (cont h.2)) (fun h => cf
      (continuousAt_snd.comp (J.emb.isInducing.continuousAt_iff.mpr h.1)))

theorem BandMap.regular
    (po : ∀ p, matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) old p)
    (pe : ∀ p, matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) ext p)
    (seam : ∀ p : Z × Time a, p.2.val = 0 →
      matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) J.map p) :
    ∀ p, matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) J.map p := by
  intro p
  rcases lt_trichotomy p.2.val 0 with lt|eq|gt
  · apply J.linear (v := (-a)⁻¹) (inv_ne_zero (neg_ne_zero.mpr ha.ne')) old p
      (fun _ _ => po _)
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds lt] with t ht
    rcases splitTime ha t with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact ⟨u,(inv_mul_cancel_left₀ (neg_ne_zero.mpr ha.ne') u.val).symm,fun z => J.left z u⟩
    · exact (not_lt.mpr u.property.1 ht).elim
  · exact seam p eq
  · apply J.linear (v := 1) one_ne_zero ext p (fun _ _ => pe _)
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds gt] with t ht
    rcases splitTime ha t with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) u.property.1) ht).elim
    · exact ⟨u,(one_mul u.val).symm,fun z => J.right z u⟩


open JointTopology.Surgery.Strip in
/-- Use either time orientation of the signed cut chart. The scale a is
the exterior coefficient of the opposite child. -/
theorem BandMap.seam {r δ sgn : ℝ} (hd : 0 < δ) (dr : δ ≤ r) (du : δ ≤ 1)
    (sign : sgn = 1 ∨ sgn = -1) (j : Z × Ioc (-r) (1:ℝ) → W.X)
    (test : ∀ (p : Z × Ioc (-r) (1:ℝ)), p.2.val = 0 → matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) j p)
    (neg : ∀ z (t : I) (s : Ioc (-r) (1:ℝ)), t.val < δ → s.val = -sgn*t.val →
      old (z,t) = j (z,s))
    (pos : ∀ z (t : I) (s : Ioc (-r) (1:ℝ)), t.val < a*δ → s.val = sgn*(t.val/a) →
      ext (z,t) = j (z,s)) (p : Z × Time a) (zero : p.2.val = 0) :
    matchesAt (pair P (ambient Subtype.val)) (charts W.smooth) J.map p := by
  have nz : sgn ≠ 0 := by rcases sign with rfl|rfl <;> norm_num
  apply J.linear (v := sgn/a) (div_ne_zero nz ha.ne') j p
  · intro u hu
    exact test _ (by change u.val = 0; rw [hu,zero,mul_zero])
  have small : ∀ᶠ t : Time a in 𝓝 p.2, |t.val| < a*δ :=
    (isOpen_lt continuous_subtype_val.abs continuous_const).eventually_mem
      (show |p.2.val| < a*δ by rw [zero,abs_zero]; exact mul_pos ha hd)
  filter_upwards [small] with t ht
  have lt : |sgn/a*t.val| < δ := by
    rw [abs_mul,abs_div,show |sgn| = 1 by rcases sign with rfl|rfl <;> norm_num,
      abs_of_pos ha,one_div,inv_mul_lt_iff₀ ha]
    exact ht
  let u : Ioc (-r) (1:ℝ) := ⟨_,lt_of_le_of_lt (neg_le_neg dr) (abs_lt.mp lt).1,
    (abs_lt.mp lt).2.le.trans du⟩
  refine ⟨u,rfl,fun z => ?_⟩
  have e : u.val = sgn/a*t.val := rfl
  rcases splitTime ha t with ⟨v,hv⟩|⟨v,hv⟩
  · rw [← hv,J.left]
    apply neg
    · rw [← hv] at ht
      change |-a*v.val| < a*δ at ht
      rw [abs_mul,abs_neg,abs_of_pos ha,abs_of_nonneg v.property.1] at ht
      exact (mul_lt_mul_iff_right₀ ha).mp ht
    · rw [e,← hv]
      change sgn/a*(-a*v.val) = _
      field_simp
  · rw [← hv,J.right]
    apply pos
    · rw [← hv] at ht
      exact (le_abs_self v.val).trans_lt ht
    · rw [e,← hv]
      change sgn/a*v.val = _
      ring

end BandRegular

open SmoothManifolds JointTopology.Surgery.Strip

/-- Smoothly absorb a variable part of an exterior product. The two
displayed germ equations are tested in the signed chart of the cut.
The old embedding is unchanged away from the prescribed neighborhood. -/
theorem extend {Y : Body.{0} (d+1)} [CompactSpace Y.X]
    {Q : Set M.X} (cq : IsCompact Q)
    {e : Y.X → W.X} {m : M.X × I → Y.X} {k : ↥Q × I → W.X}
    (ee : IsEmbedding e) (em : IsEmbedding m) (ek : IsEmbedding k)
    (pe : ∀ p, matchesAt (charts Y.smooth) (charts W.smooth) e p)
    (pm : ∀ p, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts Y.smooth) m p)
    (pk : ∀ p, matchesAt (pair (levelPlots M Q) (ambient Subtype.val)) (charts W.smooth) k p)
    (link : ∀ y (z : ↥Q) t, e y = k (z,t) ↔ y = m (z.val,0) ∧ t = 0)
    (near : ∀ z, range m ∈ 𝓝 (m (z,0))) {O : Set Y.X} (op : IsOpen O)
    (sub : ∀ z, m (z,0) ∈ O)
    {w : M.X → ℝ} (cw : Continuous w) (sw : tsupport w ⊆ interior Q)
    (pw : ∀ {n} (s : Set (ModelData.Euclidean n)) (u : s → M.X) t,
      charts M.smooth s u t → ambient id s (w ∘ u) t)
    {a r δ sgn : ℝ} (ha : 0 < a) (hd : 0 < δ) (dr : δ ≤ r) (du : δ ≤ 1)
    (sign : sgn = 1 ∨ sgn = -1) (j : Band M r → W.X)
    (test : ∀ (p : Band M r), p.2.val = 0 → matchesAt
      (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j p)
    (neg : ∀ z (t : I) (s : Ioc (-r) (1:ℝ)), t.val < δ → s.val = -sgn*t.val →
      e (m (z,t)) = j (z,s))
    (pos : ∀ (z : ↥Q) (t : I) (s : Ioc (-r) (1:ℝ)), t.val < a*δ → s.val = sgn*(t.val/a) →
      k (z,t) = j (z.val,s)) :
    ∃ (b : ℝ) (hb : 0 < b) (ba : b ≤ a)
      (F : Push ha hb ba e (m ∘ Prod.map (Subtype.val : Q → M.X) id) k (w ∘ Subtype.val)),
      b < a*δ ∧ closure {y | F.map y ≠ e y} ⊆ O ∧
      ∀ y, matchesAt (charts Y.smooth) (charts W.smooth) F.map y := by
  let := M.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  let := Y.smooth.topologicalManifold.hausdorff
  let := W.smooth.topologicalManifold.hausdorff
  obtain ⟨b,hb,ba,F,small,control⟩ := localized cq ee em ek link near op sub cw sw ha hd
  refine ⟨b,hb,ba,F,small,fun _ h => (control _ h).1,?_⟩
  apply F.regular (P := levelPlots M Q) ee pe
  · exact fun _ n s f t _ => pm _ n s (Prod.map Subtype.val id ∘ f) t rfl
  · exact fun s u t h => pw s (Subtype.val ∘ u) t h
  · exact fun _ h => (control _ h).2.1
  intro p _
  apply F.band.regular _ pk
  · intro u h
    exact F.band.seam hd dr du sign (j ∘ Prod.map Subtype.val id)
      (fun v hv n s f t eq => test _ hv n s (Prod.map Subtype.val id ∘ f) t
        (congrArg (Prod.map Subtype.val id) eq))
      (fun z => neg z.val) pos u h
  · intro z n s f t _
    exact (pm _ n s (Prod.map Subtype.val id ∘ f) t rfl).trans
      (pe _ n s (m ∘ Prod.map Subtype.val id ∘ f) t rfl)


/-- Body coordinates of an end product, before changing its placement. -/
structure Coordinates {Y : Body.{0} (d+1)} (F : Face Y M) (e : Y.X → W.X)
    (R : ProductRegion W.X) where
  map : M.X × I → Y.X
  emb : IsEmbedding map
  zero : ∀ x, map (x,0) = F.map x
  near : ∀ x, range map ∈ 𝓝 (F.map x)
  plots : ∀ p, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts Y.smooth) map p
  placed : ∀ x t (p : ↥R.base), p.val = e (F.map x) → e (map (x,t)) = R.map (p,t)

section Aligned
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)

/-- Common signed coordinates, retaining both original collar charts for
the subsequent reparametrization of exterior fibers. -/
structure Alignment where
  left : Place (patches W.smooth.smoothStructure.val) L
  same : range left.e = range (E.restrict cut.left).e
  fixed : ∀ z, z ∈ range L.incoming.map ∨ E.e (cut.i z) ∈ D.centers →
    left.e z = E.e (cut.i z)
  meet : ∀ x y, left.e x = E.e (cut.j y) ↔
    ∃ z, L.outgoing.map z = x ∧ R.incoming.map z = y
  lower : Coordinates (W := W) L.outgoing (E.restrict cut.left).e D.H.finish
  upper : Coordinates (W := W) R.incoming (E.restrict cut.right).e G.H.start
  radius : ℝ
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ radius
  unit : δ ≤ 1
  j : Band M radius → W.X
  smooth : ∀ (p : Band M radius), p.2.val = 0 → matchesAt (pair (charts M.smooth) (ambient Subtype.val))
    (charts W.smooth) j p
  neg : ∀ z (t : I) (u : Ioc (-radius) (1:ℝ)), t.val < δ → u.val = -t.val →
    left.e (lower.map (z,t)) = j (z,u)
  posEq : ∀ z (t : I) (u : Ioc (-radius) (1:ℝ)), t.val < δ → u.val = t.val →
    E.e (cut.j (upper.map (z,t))) = j (z,u)

theorem alignment : Nonempty (Alignment D G) := by
  obtain ⟨φ,r,δ,j,diff,fix,supp,hd,du,dr,_,pj,up,dn⟩ := CutStrip.matched D G
  let e := Reorder.Sort.asHomeo (X := L.W) (Y := L.W) diff
  let H : Place (patches W.smooth.smoothStructure.val) L :=
    ⟨(E.restrict cut.left).e ∘ e,(E.restrict cut.left).emb.comp e.isEmbedding,
      fun _ _ _ f t _ => (DGlue.diffeoPlots diff f t).trans
        ((E.restrict cut.left).plots _ _ _ (e ∘ f) t rfl)⟩
  have lo := D.H.top
  have hi := G.H.bottom
  rw [D.high,D.region] at lo
  rw [G.low,G.region] at hi
  obtain ⟨m,em,bm,nm,pm,cm⟩ := EndCollar.full (E.restrict cut.left) L.outgoing D.H.finish
    lo D.marked.2.2.2.2.2.1 D.outgoing
  obtain ⟨n,en,bn,nn,pn,cn⟩ := EndCollar.full (E.restrict cut.right) R.incoming G.H.start
    hi G.marked.2.2.2.2.1 G.incoming
  refine ⟨⟨H,?_,?_,?_,⟨m,em,bm,nm,pm,cm⟩,⟨n,en,bn,nn,pn,cn⟩,r,δ,hd,dr,du,j,?_,?_,?_⟩⟩
  · exact (range_comp (E.restrict cut.left).e e).trans (by rw [e.surjective.range_eq,image_univ])
  · intro z hz
    have hφ : φ z = z := Classical.byContradiction fun ne =>
      disjoint_left.mp supp (subset_closure ne) hz
    exact congrArg (E.e ∘ cut.i) hφ
  · intro x y
    change E.e (cut.i (e x)) = E.e (cut.j y) ↔ _
    rw [E.emb.injective.eq_iff,cut.meet]
    apply exists_congr
    intro z
    have hφ : e (L.outgoing.map z) = L.outgoing.map z := fix (mem_range_self z)
    exact and_congr_left' ((congrArg (fun a => a = e x) hφ.symm).to_iff.trans e.injective.eq_iff)
  · rw [← body_tests W]
    exact fun p h => pj p h.le
  · intro z t u ht hu
    have mem : E.e (cut.i (L.outgoing.map z)) ∈ D.H.finish.base := by
      rw [lo.1]; exact mem_range_self z
    exact (dn (z,u) t ⟨_,mem⟩ (m (z,t)) hu ht rfl (cm _ _ _ rfl)).symm
  · intro z t u _ hu
    have mem : E.e (cut.j (R.incoming.map z)) ∈ G.H.start.base := by
      rw [hi.1]; exact mem_range_self z
    exact (cn z t ⟨_,mem⟩ rfl).trans (up (z,u) t ⟨_,mem⟩ hu rfl).symm
end Aligned

/-- Full exterior in the child body, directed away from the cut.
Its initial time agrees with the prescribed end product. -/
structure Exterior {Y : Body.{0} (d+1)} {F : Face Y M} {e : Y.X → W.X}
    {B : ProductRegion W.X} (m : Coordinates (W := W) F e B) (Q : Set M.X) where
  map : ↥Q × I → Y.X
  emb : IsEmbedding map
  plots : ∀ p, matchesAt (pair (levelPlots M Q) (ambient Subtype.val)) (charts Y.smooth) map p
  zero : ∀ z, map (z,0) = F.map z.val
  meets : ∀ z t x, map (z,t) = F.map x → t = 0 ∧ z.val = x
  scale : ℝ
  pos : 0 < scale
  small : scale < 1/2
  collar : ∀ z (t u : I), u.val = scale*t.val → map (z,u) = m.map (z.val,t)

theorem Exterior.avoid {Y : Body.{0} (d+1)} {F : Face Y M} {e : Y.X → W.X}
    {B : ProductRegion W.X} {m : Coordinates (W := W) F e B} {Q : Set M.X}
    (k : Exterior m Q) (cq : IsCompact Q) :
    ∃ O : Set Y.X, IsOpen O ∧ range F.map ⊆ O ∧
      ∀ y t, k.scale ≤ (t : I).val → k.map (y,t) ∉ O := by
  let := Y.smooth.topologicalManifold.hausdorff
  letI := isCompact_iff_compactSpace.mp cq
  let S := {p : ↥Q × I | k.scale ≤ p.2.val}
  have cs : IsClosed S := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  refine ⟨(k.map '' S)ᶜ,(cs.isCompact.image k.emb.continuous).isClosed.isOpen_compl,
    ?_,fun y t h a => a ⟨(y,t),h,rfl⟩⟩
  rintro _ ⟨x,rfl⟩ ⟨⟨y,t⟩,ht,eq⟩
  obtain ⟨rfl,_⟩ := k.meets y t x eq
  exact k.pos.not_ge ht

section Physical
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)

theorem front {Q : Set A.X} {z : ↥Q → M.X}
    (b : D.Column (levelPlots A Q) Subtype.val z)
    (m : Coordinates (W := W) L.incoming E.e D.H.start) :
    ∃ k : Exterior m Q, E.e ∘ k.map = b.map ∧ Child.Column.rate D k.scale := by
  choose v hv using fun p => b.inside (mem_range_self p)
  have eq : E.e ∘ v = b.map := funext hv
  have ev : IsEmbedding v := E.emb.of_comp_iff.mp (eq.symm ▸ b.emb)
  obtain ⟨a,ha,sa,rate,ca⟩ := b.collars
  refine ⟨⟨v,ev,?_,?_,?_,a,ha,sa,?_⟩,eq,rate⟩
  · intro p n s u t ht
    have he := E.plots _ n s (v ∘ u) t rfl
    rw [← Function.comp_assoc,eq] at he
    exact (b.regular _ n s u t ht).trans he.symm
  · exact fun y => E.emb.injective ((hv _).trans (b.lower y))
  · intro y t x hx
    have hl : b.map (y,t) ∈ D.T.low := by
      rw [D.low]
      exact ⟨x,(congrArg E.e hx.symm).trans (hv _)⟩
    obtain ⟨w,hw⟩ := hl
    have et : t = 0 := congrArg Prod.snd (D.T.cylinder.injective hw.symm)
    subst t
    exact ⟨rfl,D.incoming.injective ((b.lower y).symm.trans
      ((hv _).symm.trans (congrArg E.e hx)))⟩
  · intro y t u hu
    obtain ⟨p,hp,ep⟩ := (ca y t).1
    exact E.emb.injective ((hv _).trans ((ep u hu).symm.trans (m.placed _ _ _ hp).symm))

theorem back {P : Set M.X} {x : ↥P → A.X}
    (b : D.Column (levelPlots M P) x Subtype.val)
    (m : Coordinates (W := W) L.outgoing E.e D.H.finish) :
    ∃ k : Exterior m P, E.e ∘ k.map = b.map ∘ Prod.map id unitInterval.symm ∧ Child.Column.rate D k.scale := by
  let rev := Prod.map (id : ↥P → ↥P) unitInterval.symm
  have er : IsEmbedding rev := IsEmbedding.id.prodMap unitInterval.symmHomeomorph.isEmbedding
  choose v hv using fun p => b.inside (mem_range_self (rev p))
  have eq : E.e ∘ v = b.map ∘ rev := funext hv
  have ev : IsEmbedding v := E.emb.of_comp_iff.mp (eq.symm ▸ b.emb.comp er)
  obtain ⟨a,ha,sa,rate,ca⟩ := b.collars
  have zero (y) : v (y,0) = L.outgoing.map y.val := by
    apply E.emb.injective
    rw [hv,show rev (y,0) = (y,1) from Prod.ext rfl unitInterval.symm_zero]
    exact b.upper y
  refine ⟨⟨v,ev,?_,zero,?_,a,ha,sa,?_⟩,eq,rate⟩
  · intro p n s u t ht
    have he := E.plots _ n s (v ∘ u) t rfl
    rw [← Function.comp_assoc,eq] at he
    refine Iff.trans ?_ ((b.regular _ n s (rev ∘ u) t rfl).trans he.symm)
    refine and_congr Iff.rfl ⟨fun h => ProductRegion.symm_plot h,fun h => ?_⟩
    have e := ProductRegion.symm_plot (f := unitInterval.symm ∘ Prod.snd ∘ u) h
    simpa only [Function.comp_def,unitInterval.symm_symm] using e
  · intro y t z hz
    have hl : b.map (rev (y,t)) ∈ D.T.high := by
      rw [D.high]
      exact ⟨z,(congrArg E.e hz.symm).trans (hv _)⟩
    have et : unitInterval.symm t = 1 := by
      rcases hl with ⟨w,hw,ew⟩|hd
      · exact (congrArg Prod.snd (D.T.cylinder.injective ew.symm)).trans hw.1
      obtain ⟨i,w,_,ew⟩ := mem_iUnion.mp hd
      exact (disjoint_left.mp (b.clear i) (mem_range_self (rev (y,t))) (.inr ⟨w,ew⟩)).elim
    have t0 : t = 0 := unitInterval.symmHomeomorph.injective (et.trans unitInterval.symm_zero.symm)
    subst t
    exact ⟨rfl,D.outgoing.injective (congrArg E.e ((zero y).symm.trans hz))⟩
  · intro y t u hu
    obtain ⟨p,hp,ep⟩ := (ca y t).2
    have es : (unitInterval.symm u).val = 1-a*t.val := congrArg (fun v : ℝ => 1-v) hu
    exact E.emb.injective ((hv _).trans ((ep _ es).symm.trans (m.placed _ _ _ hp).symm))

end Physical

structure Weight (M : Closed.{0} d) (Q : Set M.X) where
  val : M.X → ℝ
  cont : Continuous val
  small : tsupport val ⊆ interior Q
  smooth : ∀ {n} (s : Set (ModelData.Euclidean n)) (u : s → M.X) t,
    charts M.smooth s u t → ambient id s (val ∘ u) t

/-- Both extensions reach the far end throughout the transition interval.
Only one is needed outside this interval. -/
theorem weights {P Q : Set M.X} (cover : interior P ∪ interior Q = univ) :
    ∃ (w : Weight M Q) (v : Weight M P) (η : M.X → I),
      PartitionData.ScalarSmooth M.smooth.smoothStructure.val (fun z => (η z).val) ∧
      tsupport (fun z => (η z).val) ⊆ interior Q ∧
      tsupport (fun z => 1 - (η z).val) ⊆ interior P ∧
      (∀ z, w.val z = 3*(η z).val) ∧ (∀ z, v.val z = 3*(1-(η z).val)) ∧
      (∀ z, 1/3 ≤ (η z).val → 1 ≤ w.val z) ∧
      (∀ z, (η z).val ≤ 2/3 → 1 ≤ v.val z) := by
  obtain ⟨η,hη,hq,hp,_⟩ := stripWeights M P Q cover
  let a := fun z => (η z).val
  have c : Continuous a := continuous_iff_continuousAt.mpr fun z => (continuous_apply (0 : Fin 1)).continuousAt.comp (hη z).1
  have hp' : ∀ {n} (s : Set (ModelData.Euclidean n)) (u : s → M.X) t,
      charts M.smooth s u t → ambient id s (a ∘ u) t :=
    fun _ _ _ h => RegularSlab.scalarPlot (S := M.smooth) (f := a) hη h
  have sc (f : M.X → ℝ) : tsupport (fun z => 3*f z) ⊆ tsupport f :=
    closure_mono (show Function.support (fun z => 3*f z) ⊆ Function.support f from
      fun z hz he => hz (by simp [he]))
  let w : Weight M Q :=
    ⟨fun z => 3*a z,continuous_const.mul c,(sc a).trans hq,
      fun s u t h => realScale (hp' s u t h) 3⟩
  let v : Weight M P :=
    ⟨fun z => 3*(1-a z),continuous_const.mul (continuous_const.sub c),
      (sc _).trans hp,fun s u t h => realPair (hp' s u t h) (hp' s u t h)
        (g := fun p => 3*(1-p.1)) (by fun_prop)⟩
  refine ⟨w,v,η,hη,hq,hp,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro z h
    change 1 ≤ 3*(η z).val
    linarith
  · intro z h
    change 1 ≤ 3*(1-(η z).val)
    linarith

section Extension
variable {Y Z : Body.{0} (d+1)}
  {F : Face Y M} {F' : Face Z M} {e₀ : Y.X → W.X} {e₁ : Z.X → W.X}
  {S T : ProductRegion W.X} {Q : Set M.X}
  {m : Coordinates (W := W) F e₀ S} {n : Coordinates (W := W) F' e₁ T}

/-- The enlarged embedding retains its explicit time profile. -/
structure Enlarged (m : Coordinates (W := W) F e₀ S)
    (k : Exterior n Q) (w : Weight M Q) (e : Y.X → W.X) (i : Z.X → W.X) (δ : ℝ) where
  b : ℝ
  hb : 0 < b
  ba : b ≤ k.scale
  shift : Push k.pos hb ba e (m.map ∘ Prod.map (Subtype.val : Q → M.X) id)
    (i ∘ k.map) (w.val ∘ Subtype.val)
  small : b < k.scale*δ
  regular : ∀ y, matchesAt (charts Y.smooth) (charts W.smooth) shift.map y

theorem enlarge [CompactSpace Y.X] (cq : IsCompact Q)
    (m : Coordinates (W := W) F e₀ S) (k : Exterior n Q) (w : Weight M Q)
    {e : Y.X → W.X} {i : Z.X → W.X} (ee : IsEmbedding e) (ei : IsEmbedding i)
    (pe : ∀ p, matchesAt (charts Y.smooth) (charts W.smooth) e p)
    (pi : ∀ p, matchesAt (charts Z.smooth) (charts W.smooth) i p)
    (meet : ∀ x y, e x = i y ↔ ∃ z, F.map z = x ∧ F'.map z = y)
    {O : Set Y.X} (op : IsOpen O) (sub : range F.map ⊆ O)
    {r δ sgn : ℝ} (hd : 0 < δ) (dr : δ ≤ r) (du : δ ≤ 1)
    (sign : sgn = 1 ∨ sgn = -1) (j : Band M r → W.X)
    (test : ∀ (p : Band M r), p.2.val = 0 → matchesAt
      (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j p)
    (neg : ∀ z (t : I) (s : Ioc (-r) (1:ℝ)), t.val < δ → s.val = -sgn*t.val →
      e (m.map (z,t)) = j (z,s))
    (pos : ∀ z (t : I) (s : Ioc (-r) (1:ℝ)), t.val < δ → s.val = sgn*t.val →
      i (n.map (z,t)) = j (z,s)) :
    ∃ H : Enlarged m k w e i δ, closure {z | H.shift.map z ≠ e z} ⊆ O := by
  have pk (p) : matchesAt (pair (levelPlots M Q) (ambient Subtype.val))
      (charts W.smooth) (i ∘ k.map) p := fun d s f t h =>
    (k.plots p d s f t h).trans (pi _ d s (k.map ∘ f) t rfl)
  have link (y) (z : ↥Q) t : e y = (i ∘ k.map) (z,t) ↔ y = m.map (z.val,0) ∧ t = 0 := by
    rw [m.zero,Function.comp_apply,meet]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨rfl,rfl⟩ := k.meets z t x h.symm
      exact ⟨hx.symm,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,rfl,(k.zero z).symm⟩
  have right (z : ↥Q) (t : I) (s : Ioc (-r) (1:ℝ)) (lt : t.val < k.scale*δ)
      (eq : s.val = sgn*(t.val/k.scale)) : (i ∘ k.map) (z,t) = j (z.val,s) := by
    have h := (div_lt_iff₀ k.pos).mpr (lt.trans_eq (mul_comm _ _))
    let u : I := ⟨_,div_nonneg t.property.1 k.pos.le,h.le.trans du⟩
    rw [Function.comp_apply,k.collar z u t (mul_div_cancel₀ _ k.pos.ne').symm]
    exact pos _ _ _ h eq
  obtain ⟨b,hb,ba,H,small,supp,reg⟩ := extend cq ee m.emb (ei.comp k.emb) pe m.plots pk
    link (fun z => by rw [m.zero]; exact m.near _) op
    (fun z => by rw [m.zero]; exact sub (mem_range_self _)) w.cont w.small w.smooth
    k.pos hd dr du sign j test neg right
  exact ⟨⟨b,hb,ba,H,small,reg⟩,supp⟩
end Extension

section Both
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  (D : Child W l (E.restrict cut.left) U)
  (G : Child W h (E.restrict cut.right) V)

/-- Two enlarged presentations in the same ambient body. They overlap
on the regular exterior. Both original central patches are fixed. -/
structure Pair where
  fit : Alignment D G
  P : Set M.X
  Q : Set M.X
  cp : IsCompact P
  cq : IsCompact Q
  cover : interior P ∪ interior Q = univ
  x : ↥P → A.X
  z : ↥Q → B.X
  pred : ∀ p, x p ∉ closure U ∧ f (x p) p.val
  succ : ∀ q, q.val ∉ closure V ∧ g q.val (z q)
  bottom : D.Column (levelPlots M P) x Subtype.val
  top : G.Column (levelPlots M Q) Subtype.val z
  down : Exterior fit.lower P
  up : Exterior fit.upper Q
  downRate : Child.Column.rate D down.scale
  upRate : Child.Column.rate G up.scale
  downEq : (E.restrict cut.left).e ∘ down.map = bottom.map ∘ Prod.map id unitInterval.symm
  upEq : (E.restrict cut.right).e ∘ up.map = top.map
  w : Weight M Q
  v : Weight M P
  η : M.X → I
  smooth : PartitionData.ScalarSmooth M.smooth.smoothStructure.val (fun y => (η y).val)
  leftWt : ∀ y, w.val y = 3*(η y).val
  rightWt : ∀ y, v.val y = 3*(1-(η y).val)
  left : Enlarged fit.lower up w fit.left.e (E.restrict cut.right).e fit.δ
  right : Enlarged fit.upper down v (E.restrict cut.right).e fit.left.e fit.δ
  leftFix : ∀ y, y ∈ range L.incoming.map ∨ E.e (cut.i y) ∈ D.centers →
    left.shift.map y = E.e (cut.i y)
  rightFix : ∀ y, y ∈ range R.outgoing.map ∨ E.e (cut.j y) ∈ G.centers →
    right.shift.map y = E.e (cut.j y)

  rightDisk : ∀ y i u, E.e (cut.j y) = G.T.disk i u → right.shift.map y = E.e (cut.j y)

  leftTail : ∀ p t, down.scale ≤ (t : I).val →
    left.shift.map (down.map (p,t)) = fit.left.e (down.map (p,t))
  rightTail : ∀ q t, up.scale ≤ (t : I).val →
    right.shift.map (up.map (q,t)) = (E.restrict cut.right).e (up.map (q,t))

theorem both
    (away : ∀ y, (¬ ∃ x ∉ closure U, f x y) → y ∉ closure V ∧ ∃ z, g y z)
    (bv : {y | ¬ ∃ z, g y z} ⊆ V) : Nonempty (Pair D G) := by
  let := L.compact
  let := R.compact
  obtain ⟨fit⟩ := alignment D G
  obtain ⟨P,Q,x,z,a,b,cp,cq,cov,pred,succ,_⟩ := seamStrips D G away bv
  obtain ⟨down,ed,rd⟩ := back D a fit.lower
  obtain ⟨up,eu,ru⟩ := front G b fit.upper
  obtain ⟨w,v,η,sm,_,_,hw,hv,_⟩ := weights (M := M) cov
  obtain ⟨O,T,_,ot,bo,bt,di,ca⟩ := D.safeNeighborhoods
  obtain ⟨N,J,on',_,bn,bj,dj,cb⟩ := G.safeNeighborhoods
  have pl := fit.left.plots
  have pr := (E.restrict cut.right).plots
  rw [body_tests W] at pl pr
  have rev (x y) : (E.restrict cut.right).e x = fit.left.e y ↔
      ∃ z, R.incoming.map z = x ∧ L.outgoing.map z = y :=
    eq_comm.trans ((fit.meet y x).trans (exists_congr fun _ => and_comm))
  obtain ⟨TL,ol,bl,al⟩ := down.avoid cp
  obtain ⟨TR,or',br,ar⟩ := up.avoid cq
  obtain ⟨left,sL⟩ := enlarge cq fit.lower up w fit.left.emb (E.restrict cut.right).emb
    pl pr fit.meet (ot.inter ol) (subset_inter bt bl) fit.pos fit.small fit.unit (sgn := 1) (.inl rfl) fit.j fit.smooth
    (by simpa only [neg_mul,one_mul] using fit.neg)
    (fun z t s h e => fit.posEq z t s h (by simpa only [one_mul] using e)) 
  let := W.smooth.topologicalManifold.hausdorff
  let K := ⋃ i, range (G.T.disk i)
  have ck : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (G.T.disks i).continuous).isClosed
  have small : range R.incoming.map ⊆ N ∩ (E.restrict cut.right).e ⁻¹' Kᶜ := by
    rintro _ ⟨y,rfl⟩
    refine ⟨bn (mem_range_self y),?_⟩
    intro hy
    obtain ⟨i,u,eu'⟩ := mem_iUnion.mp hy
    have hy' : (E.restrict cut.right).e (R.incoming.map y) ∈ G.T.low := by
      rw [G.low]; exact mem_range_self y
    obtain ⟨x,ex⟩ := hy'
    obtain ⟨z,hz,_⟩ := (G.T.glue i (x,0) u).mp (ex.trans eu'.symm)
    exact zero_ne_one (congrArg Prod.snd hz)
  obtain ⟨right,sR⟩ := enlarge cp fit.upper down v (E.restrict cut.right).emb fit.left.emb
    pr pl rev
    ((on'.inter (ck.isOpen_compl.preimage (E.restrict cut.right).emb.continuous)).inter or') (subset_inter small br) fit.pos fit.small fit.unit (sgn := -1) (.inr rfl) fit.j fit.smooth
    (fun z t s h e => fit.posEq z t s h (by simpa only [neg_neg,one_mul] using e))
    (by simpa only [neg_mul,one_mul] using fit.neg)
  refine ⟨⟨fit,P,Q,cp,cq,cov,x,z,pred,succ,a,b,down,up,rd,ru,ed,eu,w,v,η,sm,hw,hv,left,right,?_,?_,?_,?_,?_⟩⟩
  · intro y hy
    refine Eq.trans ?_ (fit.fixed y hy)
    apply Classical.byContradiction
    intro ne
    have mem := subset_closure (sL (subset_closure ne)).1
    rcases hy with hi|hc
    · exact disjoint_left.mp di (subset_closure (bo hi)) mem
    exact disjoint_left.mp ca (.inr mem) hc
  · intro y hy
    apply Classical.byContradiction
    intro ne
    have mem := subset_closure (sR (subset_closure ne)).1.1
    rcases hy with hi|hc
    · exact disjoint_left.mp dj mem (subset_closure (bj hi))
    exact disjoint_left.mp cb (.inl mem) hc

  · intro y i u eq
    exact Classical.byContradiction fun ne =>
      (sR (subset_closure ne)).1.2 (mem_iUnion.mpr ⟨i,u,eq.symm⟩)
  · exact fun p t ht => Classical.byContradiction fun ne => al p t ht (sL (subset_closure ne)).2
  · exact fun q t ht => Classical.byContradiction fun ne => ar q t ht (sR (subset_closure ne)).2

namespace Pair
variable {D G} (H : Pair D G)
def first : Place (patches W.smooth.smoothStructure.val) L :=
  ⟨H.left.shift.map,H.left.shift.emb,by rw [body_tests W]; exact H.left.regular⟩
def second : Place (patches W.smooth.smoothStructure.val) R :=
  ⟨H.right.shift.map,H.right.shift.emb,by rw [body_tests W]; exact H.right.regular⟩

theorem coverBody : range H.first.e ∪ range H.second.e = range E.e := by
  have orig : range H.fit.left.e ∪ range (E.restrict cut.right).e = range E.e := by
    rw [H.fit.same]
    change range (E.e ∘ cut.i) ∪ range (E.e ∘ cut.j) = _
    rw [range_comp,range_comp,← image_union,cut.cover,image_univ]
  change range H.left.shift.map ∪ range H.right.shift.map = _
  rw [H.left.shift.image,H.right.shift.image,← orig]
  refine Subset.antisymm ?_ (union_subset_union subset_union_left subset_union_left)
  rintro _ ((a|⟨p,_,rfl⟩)|(b|⟨p,_,rfl⟩))
  · exact .inl a
  · exact .inr ⟨_,rfl⟩
  · exact .inr b
  · exact .inl ⟨_,rfl⟩

theorem avoidsLater (i : Fin s) :
    Disjoint (range H.first.e) (range (G.T.disk i)) := by
  change Disjoint (range H.left.shift.map) _
  rw [H.left.shift.image,H.fit.same,H.upEq]
  apply disjoint_left.mpr
  rintro _ (⟨y,rfl⟩|⟨p,_,rfl⟩) ⟨u,hu⟩
  · have hy : (E.restrict cut.left).e y ∈ G.T.region := by
      rw [← hu]
      exact .inr (mem_iUnion.mpr ⟨i,u,rfl⟩)
    rw [G.region] at hy
    obtain ⟨x,ex⟩ := hy
    obtain ⟨z,ez,_⟩ := (cut.meet y x).mp (E.emb.injective ex.symm)
    have low : (E.restrict cut.left).e y ∈ G.T.low := by
      rw [G.low]
      exact ⟨z,congrArg E.e ((cut.link z).symm.trans (congrArg cut.i ez))⟩
    obtain ⟨w,ew⟩ := low
    obtain ⟨p,hp,_⟩ := (G.T.glue i (w,0) u).mp (ew.trans hu.symm)
    exact zero_ne_one (congrArg Prod.snd hp)
  · exact disjoint_left.mp (H.top.clear i) (mem_range_self p) (.inr ⟨u,hu⟩)

theorem throughRight (y : M.X) (hy : ¬ ∃ x, f x y) :
    ∃ q : ↥H.Q, q.val = y ∧ H.first.e (L.outgoing.map y) = H.top.map (q,1) := by
  have np : y ∉ H.P := fun yp => hy ⟨_,(H.pred ⟨y,yp⟩).2⟩
  have iq : y ∈ interior H.Q := (show y ∈ interior H.P ∪ interior H.Q by
    rw [H.cover]; trivial).resolve_left (fun a => np (interior_subset a))
  let q : ↥H.Q := ⟨y,interior_subset iq⟩
  have hv : H.v.val y = 0 := Classical.byContradiction fun ne =>
    np (interior_subset (H.v.small (subset_closure ne)))
  have hw : 1 ≤ H.w.val y := by rw [H.leftWt]; linarith [H.rightWt y]
  have eq := H.left.shift.full q hw
  change H.left.shift.map (H.fit.lower.map (y,0)) = _ at eq
  rw [H.fit.lower.zero] at eq
  exact ⟨q,rfl,eq.trans (congrFun H.upEq (q,1))⟩

theorem throughLeft (y : M.X) (hy : ¬ ∃ z, g y z) :
    ∃ p : ↥H.P, p.val = y ∧ H.second.e (R.incoming.map y) =
      H.fit.left.e (H.down.map (p,1)) := by
  have nq : y ∉ H.Q := fun yq => hy ⟨_,(H.succ ⟨y,yq⟩).2⟩
  have ip : y ∈ interior H.P := (show y ∈ interior H.P ∪ interior H.Q by
    rw [H.cover]; trivial).resolve_right (fun a => nq (interior_subset a))
  let p : ↥H.P := ⟨y,interior_subset ip⟩
  have hw : H.w.val y = 0 := Classical.byContradiction fun ne =>
    nq (interior_subset (H.w.small (subset_closure ne)))
  have hv : 1 ≤ H.v.val y := by rw [H.rightWt]; linarith [H.leftWt y]
  have eq := H.right.shift.full p hv
  change H.right.shift.map (H.fit.upper.map (y,0)) = _ at eq
  rw [H.fit.upper.zero] at eq
  exact ⟨p,rfl,eq⟩

theorem lowerAcross {y : M.X} {x : A.X} (hy : ¬ ∃ z, g y z) (fxy : f x y) :
    H.second.e (R.incoming.map y) = E.e (C.incoming.map x) := by
  obtain ⟨p,rfl,hp⟩ := H.throughLeft y hy
  have eq := congrFun H.downEq (p,1)
  change (E.restrict cut.left).e _ = H.bottom.map (p,unitInterval.symm 1) at eq
  rw [unitInterval.symm_one] at eq
  have hx := l.unique (H.pred p).2 fxy
  have ec : H.down.map (p,1) = L.incoming.map x :=
    (E.restrict cut.left).emb.injective
      (eq.trans ((H.bottom.lower p).trans (congrArg ((E.restrict cut.left).e ∘ L.incoming.map) hx)))
  rw [hp,ec,H.fit.fixed _ (.inl (mem_range_self x))]
  exact congrArg E.e (congrFun cut.base x)

theorem upperAcross {y : M.X} {z : B.X} (hy : ¬ ∃ x, f x y) (gyz : g y z) :
    H.first.e (L.outgoing.map y) = E.e (C.outgoing.map z) := by
  obtain ⟨q,rfl,hq⟩ := H.throughRight y hy
  obtain ⟨rev⟩ := h.reverse
  have ez : H.z q = z := rev.unique (H.succ q).2 gyz
  exact hq.trans ((H.top.upper q).trans
    ((congrArg ((E.restrict cut.right).e ∘ R.outgoing.map) ez).trans
      (congrArg E.e (congrFun cut.top z))))

end Pair
end Both
end Absorption

/- Change the placement of a child by using its original body coordinates.
No smoothness or continuity outside the old image is required. -/
namespace Relocate
open Classical
variable {E J : Place (patches W.smooth.smoothStructure.val) L}

def move (E J : Place (patches W.smooth.smoothStructure.val) L) (x : W.X) : W.X :=
  if h : x ∈ range E.e then J.e h.choose else x

theorem onBody (y) : move E J (E.e y) = J.e y := by
  unfold move
  rw [dite_eq_left (mem_range_self y)]
  exact congrArg J.e (E.emb.injective (mem_range_self y).choose_spec)

theorem injective (E J : Place (patches W.smooth.smoothStructure.val) L) :
    InjOn (move E J) (range E.e) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  rw [onBody,onBody] at h
  exact congrArg E.e (J.emb.injective h)

theorem onto (E J : Place (patches W.smooth.smoothStructure.val) L) :
    move E J '' range E.e = range J.e := by
  rw [← range_comp,show move E J ∘ E.e = J.e from funext onBody]

variable {Z : Type} {u : Z → W.X}

theorem factor (J : Place (patches W.smooth.smoothStructure.val) L) (sub : range u ⊆ range E.e) :
    ∃ v : Z → L.W.X, E.e ∘ v = u ∧ J.e ∘ v = move E J ∘ u := by
  choose v hv using fun z => sub (mem_range_self z)
  exact ⟨v,funext hv,funext fun z => ((congrArg (move E J) (hv z).symm).trans (onBody _)).symm⟩

theorem plots (J : Place (patches W.smooth.smoothStructure.val) L) (sub : range u ⊆ range E.e)
    {P : Plots Z} {z : Z} (h : matchesAt P (tests (patches W.smooth.smoothStructure.val)) u z) :
    matchesAt P (tests (patches W.smooth.smoothStructure.val)) (move E J ∘ u) z := by
  obtain ⟨v,a,b⟩ := factor J sub
  rw [← b]
  rw [← a] at h
  intro n s f t e
  exact (h _ _ f t e).trans ((E.plots _ n s (v ∘ f) t rfl).symm.trans
    (J.plots _ n s (v ∘ f) t rfl))

theorem emb [TopologicalSpace Z] (J : Place (patches W.smooth.smoothStructure.val) L)
    (sub : range u ⊆ range E.e) (h : IsEmbedding u) : IsEmbedding (move E J ∘ u) := by
  obtain ⟨v,a,b⟩ := factor J sub
  rw [← b]
  exact J.emb.comp (E.emb.of_comp_iff.mp (a.symm ▸ h))

theorem disjoint (J : Place (patches W.smooth.smoothStructure.val) L)
    {S T : Set W.X} (s : S ⊆ range E.e) (t : T ⊆ range E.e) (h : Disjoint S T) :
    Disjoint (move E J '' S) (move E J '' T) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact disjoint_left.mp h hx (injective E J (t hy) (s hx) e ▸ hy)


variable {l : Batch k q L r f} {U : Set A.X} (D : Child W l E U)
  (J : Place (patches W.smooth.smoothStructure.val) L)

theorem cylSub : range D.T.cyl ⊆ range E.e := D.region ▸ subset_union_left

theorem diskSub (i) : range (D.T.disk i) ⊆ range E.e := by
  rw [← D.region]
  exact (subset_iUnion (fun j => range (D.T.disk j)) i).trans subset_union_right

def trace : Trace (patches W.smooth.smoothStructure.val) ∅ k q r where
  N := D.T.N
  compact := D.T.compact
  cyl := move E J ∘ D.T.cyl
  cylinder := emb J (cylSub D) D.T.cylinder
  foot := D.T.foot
  framed := D.T.framed
  apart := D.T.apart
  interiorFeet := D.T.interiorFeet
  disk := fun i => move E J ∘ D.T.disk i
  disks := fun i => emb J (diskSub D i) (D.T.disks i)
  separate := by
    intro i j ne
    rw [range_comp,range_comp]
    exact disjoint J (diskSub D i) (diskSub D j) (D.T.separate ne)
  glue := by
    intro i p z
    exact Iff.trans ⟨injective E J (cylSub D (mem_range_self p)) (diskSub D i (mem_range_self z)),
      congrArg (move E J)⟩ (D.T.glue i p z)
  fixed := fun p => (iff_false_intro (Set.notMem_empty _)).trans (D.T.fixed p)
  away := fun _ => disjoint_empty _
  product := fun z h => plots J (cylSub D) (D.T.product z h)
  bottom := fun x => plots J (u := fun y => D.T.cyl (y,0))
    (fun _ ⟨y,hy⟩ => cylSub D ⟨(y,0),hy⟩) (D.T.bottom x)

theorem region : (trace D J).region = range J.e := by
  rw [← onto (E := E) J,← D.region]
  change range (move E J ∘ D.T.cyl) ∪ (⋃ i, range (move E J ∘ D.T.disk i)) = _
  simp only [Trace.region,range_comp,image_union,image_iUnion]

theorem low : (trace D J).low = J.low := by
  have h : (trace D J).low = move E J '' D.T.low :=
    range_comp (move E J) (fun x => D.T.cyl (x,0))
  rw [h,D.low]
  unfold Place.low
  rw [← range_comp,← Function.comp_assoc,show move E J ∘ E.e = J.e from funext onBody]

theorem highImage : (trace D J).high = move E J '' D.T.high := by
  unfold Trace.high
  simp only [trace,image_comp,image_union,image_iUnion]
  rfl

theorem high : (trace D J).high = J.high := by
  rw [highImage,D.high]
  unfold Place.high
  rw [← range_comp,← Function.comp_assoc,show move E J ∘ E.e = J.e from funext onBody]

theorem upperSub : range D.H.H.upper ⊆ range E.e := by
  rw [D.H.H.image,D.high]
  exact E.high_sub

def replacement : (trace D J).Replacement where
  M := D.H.H.M
  compact := D.H.H.compact
  upper := move E J ∘ D.H.H.upper
  emb := emb J (upperSub D) D.H.H.emb
  image := by rw [range_comp,D.H.H.image,highImage]
  smooth := fun x => plots J (upperSub D) (D.H.H.smooth x)
  side := by rw [preimage_empty,← D.H.H.side,preimage_empty]
  keep := D.H.H.keep
  insert := D.H.H.insert
  kept := D.H.H.kept
  inserted := D.H.H.inserted
  apart := D.H.H.apart
  keepSmooth := D.H.H.keepSmooth
  insertSmooth := D.H.H.insertSmooth
  meet := D.H.H.meet
  quotientMap := D.H.H.quotientMap
  oldEnd := fun p => congrArg (move E J) (D.H.H.oldEnd p)
  newEnd := fun i y => congrArg (move E J) (D.H.H.newEnd i y)
  width := D.H.H.width
  pos := D.H.H.pos
  seam := D.H.H.seam
  product := D.H.H.product
  center := D.H.H.center
  sides := D.H.H.sides


theorem member {x} {S : Set W.X} (hx : x ∈ range E.e) (sub : S ⊆ range E.e) :
    move E J x ∈ move E J '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact injective E J (sub hy) hx eq ▸ hy
  exact fun h => ⟨_,h,rfl⟩

theorem neighborhood {x} {S : Set W.X} (hx : x ∈ range E.e)
    (h : S ∈ 𝓝[range E.e] x) : move E J '' S ∈ 𝓝[range J.e] (move E J x) := by
  obtain ⟨y,rfl⟩ := hx
  rw [onBody,← J.emb.map_nhds_eq]
  rw [← E.emb.map_nhds_eq] at h
  change J.e ⁻¹' (move E J '' S) ∈ 𝓝 y
  exact Filter.mem_of_superset (show E.e ⁻¹' S ∈ 𝓝 y from h)
    (show E.e ⁻¹' S ⊆ J.e ⁻¹' (move E J '' S) from fun z hz => ⟨_,hz,onBody z⟩)

theorem closureImage {S : Set W.X} (sub : S ⊆ range E.e) :
    closure (move E J '' S) = move E J '' closure S := by
  let := W.smooth.topologicalManifold.hausdorff
  let := L.compact
  have eq : S = E.e '' (E.e ⁻¹' S) := (image_preimage_eq_of_subset sub).symm
  have cl : closure S = E.e '' closure (E.e ⁻¹' S) := by
    rw [← E.emb.continuous.isClosedMap.closure_image_eq_of_continuous E.emb.continuous,
      image_preimage_eq_of_subset sub]
  conv_lhs => rw [eq,← image_comp,show move E J ∘ E.e = J.e from funext onBody]
  rw [cl,← image_comp,show move E J ∘ E.e = J.e from funext onBody]
  exact J.emb.continuous.isClosedMap.closure_image_eq_of_continuous J.emb.continuous _

theorem rimSub (i) : range (D.H.rimChart i).chart ⊆ range E.e := by
  rintro _ ⟨⟨z,t⟩,rfl⟩
  let R := D.H.rimChart i
  obtain ⟨u,rfl⟩ := R.change.surjective t
  rcases le_total 0 u.val.1 with h|h
  · exact cylSub D ⟨_,R.oldChart (z,⟨u.val,u.property.1,h⟩)⟩
  · by_cases e : 0 ≤ u.val.1
    · exact cylSub D ⟨_,R.oldChart (z,⟨u.val,u.property.1,e⟩)⟩
    exact diskSub D i ⟨_,R.blockChart (z,⟨u.val,u.property.1,h,u.property.2.resolve_left e⟩)⟩

def rimChart (i) : (trace D J).RimChart (replacement D J) i :=
  let R := D.H.rimChart i
  { radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    domain := R.domain
    half := R.half
    openHalf := R.openHalf
    change := R.change
    chart := move E J ∘ R.chart
    emb := emb J (rimSub D i) R.emb
    product := fun p => plots J (rimSub D i) (R.product p)
    neighborhood := by
      intro p
      have n := R.neighborhood p
      rw [D.region] at n
      rw [region,range_comp]
      exact neighborhood J (rimSub D i (mem_range_self _)) n
    edge := by
      intro p
      rw [highImage,Function.comp_apply]
      exact (member J (rimSub D i (mem_range_self _))
        (show D.T.high ⊆ range E.e by rw [D.high]; exact E.high_sub)).trans (R.edge p)
    collar := R.collar
    signed := fun z t h => congrArg (move E J) (R.signed z t h)
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => congrArg (move E J) (R.oldChart p)
    blockChart := fun p => congrArg (move E J) (R.blockChart p) }

theorem zone (i) : (rimChart D J i).zone = move E J '' (D.H.rimChart i).zone :=
  by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,rfl⟩

theorem zoneSub (i) : (D.H.rimChart i).zone ⊆ range E.e :=
  (image_subset_range _ _).trans (rimSub D i)

theorem localize (i z) (h : (trace D J).cyl z ∈ closure (rimChart D J i).zone) :
    z.1 ∈ D.H.tube i := by
  let := W.smooth.topologicalManifold.hausdorff
  let := L.compact
  rw [zone,closureImage J (zoneSub D i)] at h
  exact D.H.localize i z ((member J (cylSub D (mem_range_self z))
    (closure_minimal (zoneSub D i) (isCompact_range E.emb.continuous).isClosed)).mp h)

theorem separate (i j) (ne : i ≠ j) :
    Disjoint (rimChart D J i).zone (range ((trace D J).disk j)) := by
  rw [zone]
  change Disjoint _ (range (move E J ∘ D.T.disk j))
  rw [range_comp]
  exact disjoint J (zoneSub D i) (diskSub D j) (D.H.separate i j ne)

end Relocate

namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

def disk : Fin (r+s) → Handle k q → W.X :=
  Fin.append (Relocate.trace D H.first).disk G.T.disk

theorem rightUnchanged (i : Fin s) :
    (Relocate.trace G H.second).disk i = G.T.disk i := by
  funext w
  change Relocate.move _ H.second (G.T.disk i w) = _
  obtain ⟨y,ey⟩ := Relocate.diskSub G i (mem_range_self w)
  rw [← ey,Relocate.onBody]
  exact H.rightDisk y i w ey

theorem disks (i) : IsEmbedding (H.disk i) := by
  cases i using Fin.addCases with
  | left i => rw [disk,Fin.append_left]; exact (Relocate.trace D H.first).disks i
  | right i => rw [disk,Fin.append_right]; exact G.T.disks i

theorem cross (i : Fin r) (j : Fin s) :
    Disjoint (range ((Relocate.trace D H.first).disk i)) (range (G.T.disk j)) := by
  apply (H.avoidsLater j).mono_left
  rw [← Relocate.region D H.first]
  exact (subset_iUnion (fun a => range ((Relocate.trace D H.first).disk a)) i).trans
    subset_union_right

theorem separate : Pairwise fun i j => Disjoint (range (H.disk i)) (range (H.disk j)) := by
  intro i j ne
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [disk,Fin.append_left,Fin.append_right]
  · exact (Relocate.trace D H.first).separate (fun e => ne (congrArg (Fin.castAdd s) e))
  · exact H.cross _ _
  · exact (H.cross _ _).symm
  · exact G.T.separate (fun e => ne (congrArg (Fin.natAdd r) e))

theorem earlier (i : Fin r) : ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
    ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → D.T.disk i w = H.disk (i.castAdd s) w := by
  refine ⟨⟨1/2,by constructor <;> norm_num⟩,by norm_num,?_⟩
  intro w h₁ h₂
  rw [disk,Fin.append_left]
  have hw : D.T.disk i w ∈ D.centers := mem_iUnion.mpr ⟨i,w,⟨h₁,h₂⟩,rfl⟩
  obtain ⟨y,ey⟩ := Relocate.diskSub D i (mem_range_self w)
  change _ = Relocate.move _ H.first (D.T.disk i w)
  rw [← ey,Relocate.onBody]
  exact (H.leftFix y (.inr (ey.symm ▸ hw))).symm

theorem later (i : Fin s) : ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
    ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → G.T.disk i w = H.disk (i.natAdd r) w := by
  rw [disk,Fin.append_right]
  exact ⟨1,by norm_num,fun _ _ _ => rfl⟩

variable {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem free (i w) : H.disk i (SurgeryData.free w) =
    E.e (C.outgoing.map ((F.upper i).a w)) := by
  obtain ⟨J⟩ := Labels.outerFaces l (E.e ∘ cut.i)
  obtain ⟨K⟩ := Labels.outerFaces h (E.e ∘ cut.j)
  have tr := faceTransport F J K
  cases i using Fin.addCases with
  | left i =>
    rw [disk,Fin.append_left]
    change Relocate.move _ H.first (D.T.disk i _) = _
    rw [(D.faceEquations J).2,Relocate.onBody]
    exact H.upperAcross (fun ex => (J.image _).mp ex (mem_iUnion.mpr ⟨i,w,rfl⟩)) ((tr.1 i).2 w)
  | right i =>
    rw [disk,Fin.append_right,(G.faceEquations K).2,(tr.2 i).1]
    exact congrArg E.e (congrFun cut.top _)


/-- The attaching sections of the relocated cylinders are based on the
prescribed incoming framings in the composite, in list order. -/
theorem bases :
    (∀ i : Fin r, ∀ w, (Relocate.trace D H.first).cyl (D.T.foot i w,0) =
      E.e (C.incoming.map ((F.lower (i.castAdd s)).a w))) ∧
    (∀ i : Fin s, ∀ w, (Relocate.trace G H.second).cyl (G.T.foot i w,0) =
      E.e (C.incoming.map ((F.lower (i.natAdd r)).a w))) := by
  obtain ⟨J⟩ := Labels.outerFaces l (E.e ∘ cut.i)
  obtain ⟨K⟩ := Labels.outerFaces h (E.e ∘ cut.j)
  have tr := faceTransport F J K
  constructor
  · intro i w
    change Relocate.move _ H.first (D.T.cyl _) = _
    refine (congrArg (Relocate.move _ H.first) ((D.faceEquations J).1 i w)).trans ?_
    rw [Relocate.onBody,(tr.1 i).1]
    exact (H.leftFix _ (.inl (mem_range_self _))).trans (congrArg E.e (congrFun cut.base _))
  · intro i w
    change Relocate.move _ H.second (G.T.cyl _) = _
    refine (congrArg (Relocate.move _ H.second) ((G.faceEquations K).1 i w)).trans ?_
    rw [Relocate.onBody]
    exact H.lowerAcross (fun ex => (K.domain _).mp ex (mem_iUnion.mpr ⟨i,w,rfl⟩)) ((tr.2 i).2 w)

theorem region :
    (range (Relocate.trace D H.first).cyl ∪ range (Relocate.trace G H.second).cyl) ∪
      (⋃ i, range (H.disk i)) = range E.e := by
  rw [← H.coverBody,← Relocate.region D H.first,← Relocate.region G H.second]
  unfold Trace.region
  have eq : (⋃ i, range (H.disk i)) =
      (⋃ i, range ((Relocate.trace D H.first).disk i)) ∪
      (⋃ i, range ((Relocate.trace G H.second).disk i)) := by
    ext x
    simp only [mem_iUnion,mem_union,H.rightUnchanged]
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.addCases with
      | left i => rw [disk,Fin.append_left] at hi; exact .inl ⟨i,hi⟩
      | right i => rw [disk,Fin.append_right] at hi; exact .inr ⟨i,hi⟩
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨i.castAdd s,by rw [disk,Fin.append_left]; exact hi⟩
      · exact ⟨i.natAdd r,by rw [disk,Fin.append_right]; exact hi⟩
  rw [eq]
  exact union_union_union_comm _ _ _ _

end Absorption.Pair

namespace Relocate
variable {E : Place (patches W.smooth.smoothStructure.val) L}
  (J : Place (patches W.smooth.smoothStructure.val) L)

/-- Move a closed product with its original time. The spatial coordinate is
changed by the restriction of the relocation to the base. -/
theorem transportEnd {Y : Set W.X} {R : ProductRegion W.X}
    (h : IsEnd (patches W.smooth.smoothStructure.val) ∅ Y (range E.e) R) :
    ∃ S : ProductRegion W.X,
      IsEnd (patches W.smooth.smoothStructure.val) ∅ (move E J '' Y) (range J.e) S ∧
      ∀ y : ↥R.base, ∃ z : ↥S.base, z.val = move E J y.val ∧
        ∀ t, S.map (z,t) = move E J (R.map (y,t)) := by
  have sub := h.2.2.1
  have bs : R.base ⊆ range E.e := fun y hy => sub ⟨(⟨y,hy⟩,0),R.zero _⟩
  let B := move E J '' R.base
  let a : ↥R.base → ↥B := fun y => ⟨_,y.val,y.property,rfl⟩
  have ea : IsEmbedding a := IsEmbedding.subtypeVal.of_comp_iff.mp
    (emb J (u := @Subtype.val W.X (· ∈ R.base)) (by rwa [Subtype.range_val]) .subtypeVal)
  have ontoA : Function.Surjective a := by
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  let e := ea.toHomeomorphOfSurjective ontoA
  let v := Prod.map e.symm (id : I → I)
  have ev : IsEmbedding v := e.symm.isEmbedding.prodMap .id
  have rel (y : ↥B) : move E J (e.symm y).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply y)
  let S : ProductRegion W.X := {
    base := B
    map := (move E J ∘ R.map) ∘ v
    emb := (emb J sub R.emb).comp ev
    zero := by
      intro y
      change move E J (R.map (e.symm y,0)) = _
      rw [R.zero,rel] }
  have eq (y : ↥R.base) (t : I) : S.map (e y,t) = move E J (R.map (y,t)) := by
    change move E J (R.map (e.symm (e y),t)) = _
    rw [e.symm_apply_apply]
  have im : range S.map = move E J '' range R.map := by
    refine Subset.antisymm (fun _ ⟨p,hp⟩ => ⟨_,mem_range_self (v p),hp⟩) ?_
    rintro _ ⟨_,⟨⟨y,t⟩,rfl⟩,rfl⟩
    exact ⟨_,eq y t⟩
  refine ⟨S,⟨congrArg (Set.image (move E J)) h.1,?_,?_,?_,fun _ => Iff.rfl⟩,
    fun y => ⟨e y,rfl,eq y⟩⟩
  · have bp (y : ↥R.base) : matchesAt
        (restricted (patches W.smooth.smoothStructure.val) R.base)
        (tests (patches W.smooth.smoothStructure.val)) (move E J ∘ Subtype.val) y :=
      plots J (u := @Subtype.val W.X (· ∈ R.base)) (by rwa [Subtype.range_val])
        (fun _ _ _ _ _ => Iff.rfl)
    intro p n s f t _
    have b := bp _ n s (e.symm ∘ Prod.fst ∘ f) t rfl
    have ee : (move E J ∘ Subtype.val) ∘ (e.symm ∘ Prod.fst ∘ f) =
        Subtype.val ∘ Prod.fst ∘ f := funext fun x => rel _
    rw [ee] at b
    exact (and_congr_left' b.symm).trans
      (plots J sub (h.2.1 _) n s (v ∘ f) t rfl)
  · rw [im,← onto (E := E) J]
    exact image_mono sub
  · rintro _ ⟨y,hy,rfl⟩
    rw [im]
    exact neighborhood J (bs (h.1.symm ▸ hy)) (h.2.2.2.1 y hy)


variable {l : Batch k q L r f} {U : Set A.X} (D : Child W l E U)

/-- The only chart condition here involving ambient openness is the
signed wall. The end products only require relative neighborhoods. -/
theorem transportCharts
    (walls : ∀ i z, D.T.signedWall i z → (trace D J).signedWall i z) :
    ∃ K : AttachmentCharts (trace D J), K.tube = D.H.tube := by
  have bot := D.H.bottom
  have tp := D.H.top
  rw [D.region] at bot tp
  obtain ⟨S,b,bs⟩ := transportEnd J bot
  obtain ⟨F,t,ft⟩ := transportEnd J tp
  have lowImage : (trace D J).low = move E J '' D.T.low :=
    range_comp (move E J) (fun x => D.T.cyl (x,0))
  refine ⟨{
    dim := D.H.dim
    H := replacement D J
    rimChart := rimChart D J
    original := ?_
    added := ?_
    glue := ?_
    tube := D.H.tube
    room := D.H.room
    collared := D.H.collared
    apart := D.H.apart
    inside := D.H.inside
    localize := localize D J
    separate := separate D J
    start := S
    finish := F
    bottom := by rw [lowImage,region]; exact b
    top := by rw [highImage,region]; exact t
    exterior := ?_ },rfl⟩
  · intro z hz avoid
    apply plots J (cylSub D)
    apply D.H.original z _ avoid
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    apply hz
    apply mem_iUnion.mpr
    exact ⟨i,by rw [zone]; exact ⟨_,hi,rfl⟩⟩
  · intro i p hp hw
    apply plots J (diskSub D i)
    apply D.H.added i p _ hw
    rw [zone] at hp
    exact fun hm => hp ⟨_,hm,rfl⟩
  · intro i z hz
    apply walls i z
    apply D.H.glue i z
    rw [zone] at hz
    exact fun hm => hz ⟨_,hm,rfl⟩
  · obtain ⟨a,pa,sa,ex⟩ := D.H.exterior
    refine ⟨a,pa,sa,?_⟩
    intro x hx u
    obtain ⟨⟨y,ey,ly⟩,⟨z,ez,lz⟩⟩ := ex x hx u
    obtain ⟨y',ey',ly'⟩ := bs y
    obtain ⟨z',ez',lz'⟩ := ft z
    exact ⟨⟨y',ey'.trans (congrArg _ ey),fun v hv =>
      (ly' u).trans (congrArg _ (ly v hv))⟩,
      ⟨z',ez'.trans (congrArg _ ez),fun v hv =>
      (lz' u).trans (congrArg _ (lz v hv))⟩⟩
open SmoothManifolds.ModelData JointTopology.Surgery.Radial
open Filter in
theorem euclideanOpen {O : Set (V (d+1))} (o : IsOpen O) {f : ↥O → W.X}
    (cf : Continuous f) (hf : Function.Injective f) : IsOpen (range f) := by
  let e : Euclidean (d+1) ≃L[ℝ] V (d+1) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨c,_,hc⟩ := W.smooth.smoothStructure.property.1.1 (f p)
  let B := f ⁻¹' c.source
  let D := Subtype.val '' B
  have od : IsOpen D := o.isOpenEmbedding_subtypeVal.isOpenMap B (c.open_source.preimage cf)
  let i : ↥D → ↥O := fun x => ⟨x.val, by
    obtain ⟨y,_,hy⟩ := x.property; rw [← hy]; exact y.property⟩
  have hi (x : D) : f (i x) ∈ c.source := by
    obtain ⟨y,hy,h⟩ := x.property
    rw [show i x = y from Subtype.ext h.symm]
    exact hy
  let j : W.X → V (d+1) := fun y => e (c y).val
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cg : Continuous (j ∘ f ∘ i) := e.continuous.comp
    (continuous_subtype_val.comp (c.continuousOn.comp_continuous (cf.comp ci) hi))
  have ig : Function.Injective (j ∘ f ∘ i) := fun x y h =>
    Subtype.ext (congrArg (Subtype.val : ↥O → V (d+1)) (hf (c.injOn (hi x) (hi y) (Subtype.ext (e.injective h)))))
  have op := (P202.InvarianceDomain.isOpenMap_injection d D od _ cg ig).isOpen_range
  have cj : ContinuousAt j (f p) := e.continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hc))
  have mem : j (f p) ∈ range (j ∘ f ∘ i) := ⟨⟨p.val,p,hc,rfl⟩,rfl⟩
  filter_upwards [cj.preimage_mem_nhds (op.mem_nhds mem),c.open_source.mem_nhds hc] with y hy hyc
  obtain ⟨x,hx⟩ := hy
  exact ⟨i x,c.injOn (hi x) hyc (Subtype.ext (e.injective hx))⟩

/-- Use the positive radius r+t as the signed wall parameter.
The second factor lies strictly inside its disk. -/
theorem wallOpen {U : Set (Wall k q)} {r : ℝ} (dim : k+q = d+1)
    (o : IsOpen U) (v : U ⊆ {p | ‖p.2.val‖ < 1})
    {j : Band U r → W.X} (ej : IsEmbedding j) : IsOpen (range j) := by
  let e : V (d+1) ≃L[ℝ] V k × V q :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,dim])
  let B := {x : V (d+1) | (e x).1 ≠ 0 ∧ ‖(e x).2‖ < 1}
  have ob : IsOpen B := (isOpen_ne_fun e.continuous.fst continuous_const).inter
    (isOpen_lt e.continuous.snd.norm continuous_const)
  let w : ↥B → Wall k q := fun x =>
    (⟨normalizeV (e x.val).1, normalizeV_norm x.property.1⟩,⟨(e x.val).2,x.property.2.le⟩)
  let t : ↥B → ℝ := fun x => ‖(e x.val).1‖ - r
  have ce := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ B))
  have cw : Continuous w :=
    ((ce.fst.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property.1)).smul ce.fst
      |>.subtype_mk _).prodMk (ce.snd.subtype_mk _)
  have ct : Continuous t := ce.fst.norm.sub continuous_const
  let S := w ⁻¹' U ∩ t ⁻¹' Ioo (-r) r
  let O := Subtype.val '' S
  have oo : IsOpen O := ob.isOpenEmbedding_subtypeVal.isOpenMap _
    ((o.preimage cw).inter (isOpen_Ioo.preimage ct))
  let i : ↥O → ↥B := fun x => ⟨x.val, by
    obtain ⟨y,_,hy⟩ := x.property; rw [← hy]; exact y.property⟩
  have hi (x : O) : i x ∈ S := by
    obtain ⟨y,hy,h⟩ := x.property
    rw [show i x = y from Subtype.ext h.symm]
    exact hy
  let a : ↥O → Band U r := fun x => (⟨w (i x),(hi x).1⟩,⟨t (i x),(hi x).2⟩)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ca : Continuous a := ((cw.comp ci).subtype_mk _).prodMk ((ct.comp ci).subtype_mk _)
  have ia : Function.Injective a := by
    intro x y h
    have hn : ‖(e x.val).1‖ = ‖(e y.val).1‖ :=
      by
        have ht : ‖(e x.val).1‖ - r = ‖(e y.val).1‖ - r := congrArg (fun z => z.2.val) h
        linarith
    apply Subtype.ext
    apply e.injective
    refine Prod.ext ?_ (congrArg (fun z => z.1.val.2.val) h)
    have h₁ : ‖(e x.val).1‖⁻¹ • (e x.val).1 = ‖(e y.val).1‖⁻¹ • (e y.val).1 :=
      congrArg (fun z => z.1.val.1.val) h
    rw [← hn] at h₁
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr (i x).property.1)) h₁
  have sa : Function.Surjective a := by
    rintro ⟨p,u⟩
    let b := r + u.val
    have pos : 0 < b := by unfold b; linarith [u.property.1]
    let x := e.symm (b • p.val.1.val,p.val.2.val)
    have ex : e x = (b • p.val.1.val,p.val.2.val) := e.apply_symm_apply _
    have hn : ‖(e x).1‖ = b := by
      rw [ex]; simp [norm_smul,Real.norm_eq_abs,abs_of_pos pos,p.val.1.property]
    have hx : x ∈ B := by
      refine ⟨norm_ne_zero_iff.mp (hn.symm ▸ pos.ne'),?_⟩
      rw [ex]; exact v p.property
    have hw : w ⟨x,hx⟩ = p.val := by
      apply Prod.ext <;> apply Subtype.ext
      · change ‖(e x).1‖⁻¹ • (e x).1 = _
        rw [hn,ex]; exact inv_smul_smul₀ pos.ne' _
      exact congrArg Prod.snd ex
    have ht : t ⟨x,hx⟩ = u.val := by
      change ‖(e x).1‖ - r = _
      rw [hn]; unfold b; ring
    have hs : (⟨x,hx⟩ : ↥B) ∈ S :=
      ⟨show w _ ∈ U from hw.symm ▸ p.property,show t _ ∈ Ioo (-r) r from ht.symm ▸ u.property⟩
    exact ⟨⟨x,_,hs,rfl⟩,Prod.ext (Subtype.ext hw) (Subtype.ext ht)⟩
  have op := euclideanOpen (W := W) oo (ej.continuous.comp ca) (ej.injective.comp ia)
  rwa [range_comp,sa.range_eq,image_univ] at op

theorem transportWall (i z) (hz : D.T.signedWall i z)
    :
    (trace D J).signedWall i z := by
  obtain ⟨V,a,o,m,p,v,j,l',h,pj,pl,ph,c,b⟩ := hz
  have sub : range j ⊆ range E.e := by
    rintro _ ⟨⟨x,t⟩,rfl⟩
    rcases le_total 0 t.val with ht|ht
    · let u : ↥(Ico (0:ℝ) a) := ⟨t.val,ht,t.property.2⟩
      exact cylSub D ⟨_,(b (x,u) t rfl).1.symm⟩
    · let u : ↥(Ico (0:ℝ) a) := ⟨-t.val,neg_nonneg.mpr ht,by linarith [t.property.1]⟩
      let s : ↥(Ioo (-a) a) := ⟨-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
      exact diskSub D i ⟨_,((b (x,u) s rfl).2 t (neg_neg _).symm).symm⟩
  refine ⟨V,a,o,m,p,v,move E J ∘ j,l',h,
    ⟨⟨emb J sub pj.1.toIsEmbedding,wallOpen (W := W) D.H.dim o v (emb J sub pj.1.toIsEmbedding)⟩,
      fun w => plots J sub (pj.2 w)⟩,pl,ph,c,?_⟩
  intro w t e
  exact ⟨congrArg _ (b w t e).1,fun s es => congrArg _ ((b w t e).2 s es)⟩

end Relocate
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

theorem throughLeftOutside (y : M.X) (hy : y ∉ H.Q) :
    ∃ p : ↥H.P, p.val = y ∧ H.second.e (R.incoming.map y) =
      H.fit.left.e (H.down.map (p,1)) := by
  have nq := hy
  have ip : y ∈ interior H.P := (show y ∈ interior H.P ∪ interior H.Q by
    rw [H.cover]; trivial).resolve_right (fun a => nq (interior_subset a))
  let p : ↥H.P := ⟨y,interior_subset ip⟩
  have hw : H.w.val y = 0 := Classical.byContradiction fun ne =>
    nq (interior_subset (H.w.small (subset_closure ne)))
  have hv : 1 ≤ H.v.val y := by rw [H.rightWt]; linarith [H.leftWt y]
  have eq := H.right.shift.full p hv
  change H.right.shift.map (H.fit.upper.map (y,0)) = _ at eq
  rw [H.fit.upper.zero] at eq
  exact ⟨p,rfl,eq⟩

theorem lowerOutside {y : M.X} {x : A.X} (hy : y ∉ H.Q) (fxy : f x y) :
    H.second.e (R.incoming.map y) = E.e (C.incoming.map x) := by
  obtain ⟨p,rfl,hp⟩ := H.throughLeftOutside y hy
  have eq := congrFun H.downEq (p,1)
  change (E.restrict cut.left).e _ = H.bottom.map (p,unitInterval.symm 1) at eq
  rw [unitInterval.symm_one] at eq
  have hx := l.unique (H.pred p).2 fxy
  have ec : H.down.map (p,1) = L.incoming.map x :=
    (E.restrict cut.left).emb.injective
      (eq.trans ((H.bottom.lower p).trans (congrArg ((E.restrict cut.left).e ∘ L.incoming.map) hx)))
  rw [hp,ec,H.fit.fixed _ (.inl (mem_range_self x))]
  exact congrArg E.e (congrFun cut.base x)


theorem earlierSupport (i) (z) (hz : z ∈ closure (D.H.tube i)) :
    (Relocate.trace D H.first).cyl (z,0) ∈ (E.e ∘ C.incoming.map) '' U := by
  obtain ⟨x,hx,eq⟩ := D.support i z hz
  refine ⟨x,hx,?_⟩
  change E.e _ = Relocate.move _ H.first (D.T.cyl _)
  refine Eq.trans ?_ (congrArg (Relocate.move _ H.first) eq)
  rw [Function.comp_apply,Relocate.onBody]
  exact ((H.leftFix _ (.inl (mem_range_self x))).trans (congrArg E.e (congrFun cut.base x))).symm

theorem laterSupport {O : Set A.X}
    (pull : ∀ y ∈ closure V, ∃ x ∈ O, f x y)
    (sep : ∀ x ∈ closure U, ∀ y ∈ closure V, ¬ f x y)
    (i) (z) (hz : z ∈ closure (G.H.tube i)) :
    (Relocate.trace G H.second).cyl (z,0) ∈ (E.e ∘ C.incoming.map) '' (O \ closure U) := by
  obtain ⟨y,hy,eq⟩ := G.support i z hz
  have cy := subset_closure hy
  obtain ⟨x,hx,xy⟩ := pull y cy
  refine ⟨x,⟨hx,fun cx => sep x cx y cy xy⟩,?_⟩
  change E.e _ = Relocate.move _ H.second (G.T.cyl _)
  refine Eq.trans ?_ (congrArg (Relocate.move _ H.second) eq)
  rw [Function.comp_apply,Relocate.onBody]
  exact (H.lowerOutside (fun hq => (H.succ ⟨y,hq⟩).1 cy) xy).symm

/-- On the entire closed interpolation interval both displaced faces
reach the opposite end of the regular column. -/
theorem overlap (y : M.X) (lo : 1/3 ≤ (H.η y).val) (hi : (H.η y).val ≤ 2/3) :
    y ∈ interior H.P ∩ interior H.Q ∧
    H.first.e (L.outgoing.map y) = E.e (C.outgoing.map (H.z
      ⟨y,by
        apply interior_subset
        apply H.w.small
        apply subset_closure
        change H.w.val y ≠ 0
        rw [H.leftWt]; linarith⟩)) ∧
    H.second.e (R.incoming.map y) = E.e (C.incoming.map (H.x
      ⟨y,by
        apply interior_subset
        apply H.v.small
        apply subset_closure
        change H.v.val y ≠ 0
        rw [H.rightWt]; linarith⟩)) := by
  have hw : 1 ≤ H.w.val y := by rw [H.leftWt]; linarith
  have hv : 1 ≤ H.v.val y := by rw [H.rightWt]; linarith
  have ip := H.v.small (subset_closure (show y ∈ Function.support H.v.val from
    (zero_lt_one.trans_le hv).ne'))
  have iq := H.w.small (subset_closure (show y ∈ Function.support H.w.val from
    (zero_lt_one.trans_le hw).ne'))
  let p : ↥H.P := ⟨y,interior_subset ip⟩
  let q : ↥H.Q := ⟨y,interior_subset iq⟩
  refine ⟨⟨ip,iq⟩,?_,?_⟩
  · have eq := H.left.shift.full q hw
    change H.left.shift.map (H.fit.lower.map (y,0)) = _ at eq
    rw [H.fit.lower.zero] at eq
    exact eq.trans ((congrFun H.upEq (q,1)).trans
      ((H.top.upper q).trans (congrArg E.e (congrFun cut.top _))))
  · have eq := H.right.shift.full p hv
    change H.right.shift.map (H.fit.upper.map (y,0)) = _ at eq
    rw [H.fit.upper.zero] at eq
    have ec := congrFun H.downEq (p,1)
    change (E.restrict cut.left).e _ = H.bottom.map (p,unitInterval.symm 1) at ec
    rw [unitInterval.symm_one] at ec
    have ed : H.down.map (p,1) = L.incoming.map (H.x p) :=
      (E.restrict cut.left).emb.injective (ec.trans (H.bottom.lower p))
    rw [Function.comp_apply,ed,H.fit.fixed _ (.inl (mem_range_self _))] at eq
    exact eq.trans (congrArg E.e (congrFun cut.base _))

end Absorption.Pair

namespace Absorption
open private smoothFiberInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntervalCompress
open Real
open scoped ContDiff

/-- Smooth increasing time coordinates on a whole line, with the
two unit endpoints at the prescribed ends of the combined fiber. -/
structure Profile (a : ℝ) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  pos : ∀ t, 0 < deriv val t
  onto : Function.Surjective val
  start : val 0 = -a
  finish : val 1 = 1

namespace Profile
variable {a : ℝ} (L R : Profile a)

theorem mono : StrictMono L.val := strictMono_of_deriv_pos L.pos

def blend (p : ℝ × ℝ) : ℝ :=
  (1 - smoothTransition (3*p.1-1)) * L.val p.2 +
    smoothTransition (3*p.1-1) * R.val p.2

theorem smoothBlend : ContDiff ℝ ∞ (blend L R) := by
  have c : ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothTransition (3*p.1-1)) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub c).mul (L.smooth.comp contDiff_snd)).add
    (c.mul (R.smooth.comp contDiff_snd))

theorem blendLeft {w : ℝ} (hw : w ≤ 1/3) (t : ℝ) :
    L.blend R (w,t) = L.val t := by
  simp [blend,smoothTransition.zero_of_nonpos (show 3*w-1 ≤ 0 by linarith)]

theorem blendRight {w : ℝ} (hw : 2/3 ≤ w) (t : ℝ) :
    L.blend R (w,t) = R.val t := by
  simp [blend,smoothTransition.one_of_one_le (show 1 ≤ 3*w-1 by linarith)]

theorem blendPos (w t : ℝ) : 0 < deriv (fun x => L.blend R (w,x)) t := by
  let c := smoothTransition (3*w-1)
  have h := (((L.smooth.differentiable (by simp) t).hasDerivAt).const_mul (1-c)).add
    (((R.smooth.differentiable (by simp) t).hasDerivAt).const_mul c)
  change 0 < deriv (fun x => (1-c)*L.val x + c*R.val x) t
  rw [show deriv (fun x => (1-c)*L.val x + c*R.val x) t = (1-c)*deriv L.val t + c*deriv R.val t from h.deriv]
  have lo : 0 ≤ c := smoothTransition.nonneg _
  rcases (smoothTransition.le_one (3*w-1)).eq_or_lt with e|e
  · change c = 1 at e
    simpa [e] using R.pos t
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) (L.pos _))
    (mul_nonneg lo (R.pos _).le)

theorem blendSurj (w : ℝ) : Function.Surjective (fun t => L.blend R (w,t)) := by
  intro x
  obtain ⟨l,hl⟩ := L.onto x
  obtain ⟨r,hr⟩ := R.onto x
  have c : Continuous (fun t => L.blend R (w,t)) :=
    (L.smoothBlend R).continuous.comp (continuous_const.prodMk continuous_id)
  have hc := smoothTransition.nonneg (3*w-1)
  have hd := sub_nonneg.mpr (smoothTransition.le_one (3*w-1))
  have eq : (1-smoothTransition (3*w-1))*x + smoothTransition (3*w-1)*x = x := by ring
  have b : x ∈ Icc (L.blend R (w,min l r)) (L.blend R (w,max l r)) := by
    constructor
    · exact le_trans (add_le_add
        (mul_le_mul_of_nonneg_left ((L.mono.monotone (min_le_left l r)).trans_eq hl) hd)
        (mul_le_mul_of_nonneg_left ((R.mono.monotone (min_le_right l r)).trans_eq hr) hc)) eq.le
    · exact le_trans eq.ge (add_le_add
        (mul_le_mul_of_nonneg_left (hl.symm.trans_le (L.mono.monotone (le_max_left l r))) hd)
        (mul_le_mul_of_nonneg_left (hr.symm.trans_le (R.mono.monotone (le_max_right l r))) hc))
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show min l r ≤ max l r from min_le_max) c.continuousOn b
  exact ⟨t,ht⟩

def atWeight (w : ℝ) : Profile a where
  val t := L.blend R (w,t)
  smooth := (L.smoothBlend R).comp (contDiff_const.prodMk contDiff_id)
  pos := L.blendPos R w
  onto := L.blendSurj R w
  start := by simp only [blend,L.start,R.start]; ring
  finish := by simp only [blend,L.finish,R.finish]; ring

def inv (x : ℝ) := (L.onto x).choose

theorem apply_inv (x) : L.val (L.inv x) = x := (L.onto x).choose_spec

theorem inv_apply (x) : L.inv (L.val x) = x := L.mono.injective (L.apply_inv _)

theorem smoothInverse :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (L.atWeight R p.1).inv p.2) :=
  smoothFiberInverse _ _ (L.smoothBlend R) (L.blendPos R)
    (fun w => (L.atWeight R w).inv_apply) (fun w => (L.atWeight R w).apply_inv)

theorem inside (x : ℝ) : L.val x ∈ Icc (-a) 1 ↔ x ∈ Icc (0:ℝ) 1 := by
  rw [mem_Icc,← L.start,← L.finish,L.mono.le_iff_le,L.mono.le_iff_le]
  rw [L.finish]; exact Iff.rfl

def interval : I ≃ₜ ↥(Icc (-a) 1) :=
  let j : I → ↥(Icc (-a) 1) := fun t => ⟨L.val t.val,(L.inside _).mpr t.property⟩
  have e : IsEmbedding j := (show Continuous j from
    (L.smooth.continuous.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (L.mono.injective (congrArg Subtype.val h))) |>.isEmbedding
  e.toHomeomorphOfSurjective (by
    rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := L.onto x
    exact ⟨⟨t,(L.inside _).mp hx⟩,rfl⟩)

end Profile
end Absorption
namespace Absorption.Profile
open Real
open scoped ContDiff
variable {a b : ℝ}

/-- The first displaced cylinder, measured in units of the second. -/
def first (ha : 0 < a) (hb : 0 < b) (le : b ≤ a) : Profile a where
  val t := advance b (1,a*(t-1))
  smooth := (advance_smooth b).comp (by fun_prop)
  pos := by
    intro t
    have c : ContDiff ℝ ∞ (fun x : ℝ => advance b (1,x)) :=
      (advance_smooth b).comp (contDiff_const.prodMk contDiff_id)
    have d := (c.differentiable (by simp) (a*(t-1))).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const 1).const_mul a)
    exact d.deriv.symm ▸ (mul_pos (advance_deriv hb 1 (a*(t-1))) (mul_pos ha one_pos))
  onto := by
    intro x
    obtain ⟨j,_,eq⟩ := advance_inverse hb
    refine ⟨j (1,x)/a+1,?_⟩
    change advance b (1,a*(j (1,x)/a+1-1)) = x
    rw [add_sub_cancel_right,mul_div_cancel₀ _ ha.ne']
    exact (eq 1 x).2
  start := by
    simp only [zero_sub,mul_neg_one]
    exact advance_fixed hb 1 _ (.inr (neg_le_neg le))
  finish := by simp [advance_zero hb,smoothTransition.one_of_one_le (le_refl (1:ℝ))]

/-- Reverse both the domain and the signed line, exchanging the units. -/
def reverse (ha : 0 < a) (L : Profile (1/a)) : Profile a where
  val t := -a * L.val (1-t)
  smooth := contDiff_const.mul (L.smooth.comp (by fun_prop))
  pos := by
    intro t
    have d := ((L.smooth.differentiable (by simp) (1-t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).const_mul (-a)
    rw [show deriv (fun x => -a * L.val (1-x)) t = -a*(deriv L.val (1-t) * -1) from d.deriv]
    simpa using mul_pos ha (L.pos (1-t))
  onto := by
    intro x
    obtain ⟨y,hy⟩ := L.onto (x/(-a))
    refine ⟨1-y,?_⟩
    change -a * L.val (1-(1-y)) = x
    rw [sub_sub_cancel,hy,mul_div_cancel₀ _ (neg_ne_zero.mpr ha.ne')]
  start := by simp [L.finish]
  finish := by simp only [sub_self,L.start]; field_simp

end Absorption.Profile
namespace Absorption.Profile
open Real
variable {a b : ℝ}

/-- Both ends are affine with the same speed on a uniform subinterval. -/
def AffineEnds (L : Profile a) (v δ : ℝ) : Prop :=
  ∀ t : ℝ, t ≤ δ → L.val t = -a + v*t ∧ L.val (1-t) = 1 - v*t

theorem firstAffine (ha : 0 < a) (hb : 0 < b) (lt : b < a) :
    ∃ δ > 0, (first ha hb lt.le).AffineEnds a δ := by
  refine ⟨min ((a-b)/a) (b/(2*a)),lt_min (div_pos (sub_pos.mpr lt) ha)
    (div_pos hb (by positivity)),?_⟩
  intro t ht
  obtain ⟨s,u⟩ := le_min_iff.mp ht
  have l := (le_div_iff₀ ha).mp s
  have r := (le_div_iff₀ (show 0 < 2*a by positivity)).mp u
  change advance b (1,a*(t-1)) = _ ∧ advance b (1,a*(1-t-1)) = _
  rw [advance_fixed hb _ _ (.inr (by linarith)),advance_end hb _ _ (by linarith),
    smoothTransition.one_of_one_le (le_refl (1:ℝ))]
  constructor <;> ring

theorem reverseAffine (ha : 0 < a) {L : Profile (1/a)} {δ : ℝ}
    (h : L.AffineEnds (1/a) δ) : (reverse ha L).AffineEnds 1 δ := by
  intro t ht
  change -a * L.val (1-t) = _ ∧ -a * L.val (1-(1-t)) = _
  rw [sub_sub_cancel,(h t ht).1,(h t ht).2]
  constructor <;> field_simp <;> ring

def speed (a w : ℝ) := (1 - smoothTransition (3*w-1))*a + smoothTransition (3*w-1)

theorem blendAffine {L R : Profile a} {δ ε : ℝ} (hl : L.AffineEnds a δ)
    (hr : R.AffineEnds 1 ε) (w : ℝ) :
    (L.atWeight R w).AffineEnds (speed a w) (min δ ε) := by
  intro t ht
  obtain ⟨s,u⟩ := le_min_iff.mp ht
  simp only [atWeight,blend,speed,(hl t s).1,(hl t s).2,(hr t u).1,(hr t u).2]
  constructor <;> ring

theorem speedBounds (ha : 0 < a) (w : ℝ) :
    0 < speed a w ∧ speed a w ≤ max a 1 := by
  let c := smoothTransition (3*w-1)
  have h : 0 ≤ c := smoothTransition.nonneg _
  have h' : c ≤ 1 := smoothTransition.le_one _
  change 0 < (1-c)*a+c ∧ (1-c)*a+c ≤ _
  constructor
  · rcases h'.eq_or_lt with e|e
    · simp [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) ha) h
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left a 1) (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left (le_max_right a 1) h]

end Absorption.Profile
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

def ratio := H.up.scale / H.down.scale

theorem ratioPos : 0 < H.ratio := div_pos H.up.pos H.down.pos

theorem leftBound : H.left.b < H.ratio := by
  apply lt_of_le_of_lt H.left.ba
  exact (lt_div_iff₀ H.down.pos).mpr
    (mul_lt_of_lt_one_right H.up.pos (by linarith [H.down.small]))

theorem rightBound : H.right.b < 1/H.ratio := by
  apply lt_of_le_of_lt H.right.ba
  rw [ratio,one_div,inv_div]
  exact (lt_div_iff₀ H.up.pos).mpr
    (mul_lt_of_lt_one_right H.down.pos (by linarith [H.up.small]))

def leftTime := Profile.first H.ratioPos H.left.hb H.leftBound.le

def rightTime := Profile.reverse H.ratioPos
  (Profile.first (one_div_pos.mpr H.ratioPos) H.right.hb H.rightBound.le)

def clock (y : M.X) := H.leftTime.atWeight H.rightTime (1-(H.η y).val)

theorem ends :
    ∃ δ > 0, ∀ y, (H.clock y).AffineEnds (Profile.speed H.ratio (1-(H.η y).val)) δ := by
  obtain ⟨δ,p,l⟩ := Profile.firstAffine H.ratioPos H.left.hb H.leftBound
  obtain ⟨ε,q,r⟩ := Profile.firstAffine (one_div_pos.mpr H.ratioPos) H.right.hb H.rightBound
  exact ⟨_,lt_min p q,fun y => Profile.blendAffine l (Profile.reverseAffine H.ratioPos r) _⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

abbrev common := ↥(H.P ∩ H.Q)
def downPart : H.common × I → W.X :=
  H.fit.left.e ∘ H.down.map ∘ Prod.map (Set.inclusion inter_subset_left) id
def upPart : H.common × I → W.X :=
  (E.restrict cut.right).e ∘ H.up.map ∘ Prod.map (Set.inclusion inter_subset_right) id

theorem band : Nonempty (BandMap H.ratioPos H.downPart H.upPart) := by
  let := M.smooth.topologicalManifold.hausdorff
  let := W.smooth.topologicalManifold.hausdorff
  letI : CompactSpace H.common := isCompact_iff_compactSpace.mp (H.cp.inter H.cq)
  refine bandMap H.ratioPos
    (H.fit.left.emb.comp (H.down.emb.comp ((IsEmbedding.inclusion _).prodMap .id)))
    ((E.restrict cut.right).emb.comp (H.up.emb.comp ((IsEmbedding.inclusion _).prodMap .id))) ?_
  rintro ⟨p,t⟩ ⟨q,u⟩
  change H.fit.left.e (H.down.map (⟨p.val,p.property.1⟩,t)) =
    E.e (cut.j (H.up.map (⟨q.val,q.property.2⟩,u))) ↔ p = q ∧ t = 0 ∧ u = 0
  rw [H.fit.meet]
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨et,ep⟩ := H.down.meets _ _ _ h.symm
    obtain ⟨eu,eq⟩ := H.up.meets _ _ _ k.symm
    exact ⟨Subtype.ext (ep.trans eq.symm),et,eu⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨p.val,(H.down.zero ⟨p.val,p.property.1⟩).symm,(H.up.zero ⟨p.val,p.property.2⟩).symm⟩

open Filter
theorem bandRegular (J : BandMap H.ratioPos H.downPart H.upPart) (p) :
    matchesAt (pair (levelPlots M (H.P ∩ H.Q)) (ambient Subtype.val))
      (charts W.smooth) J.map p := by
  have l := H.fit.left.plots
  have r := (E.restrict cut.right).plots
  rw [body_tests W] at l r
  refine J.regular ?_ ?_ ?_ p
  · intro z n s f t _
    let g := Prod.map (Set.inclusion (show H.P ∩ H.Q ⊆ H.P from inter_subset_left)) (id : I → I)
    exact (H.down.plots _ n s (g ∘ f) t rfl).trans (l _ n s (H.down.map ∘ g ∘ f) t rfl)
  · intro z n s f t _
    let g := Prod.map (Set.inclusion (show H.P ∩ H.Q ⊆ H.Q from inter_subset_right)) (id : I → I)
    exact (H.up.plots _ n s (g ∘ f) t rfl).trans (r _ n s (H.up.map ∘ g ∘ f) t rfl)
  intro z hz
  let g := Prod.map (Subtype.val : H.common → M.X) (id : Ioc (-H.fit.radius) (1:ℝ) → _)
  apply J.linear (v := H.up.scale⁻¹) (inv_ne_zero H.up.pos.ne') (H.fit.j ∘ g) z
  · intro u hu n s f t e
    exact H.fit.smooth _ (show (g (z.1,u)).2.val = 0 by
      change u.val = 0; rw [hu,hz,mul_zero]) n s (g ∘ f) t (congrArg g e)
  have small : ∀ᶠ t : Time H.ratio in 𝓝 z.2, |H.up.scale⁻¹*t.val| < H.fit.δ :=
    (isOpen_lt (continuous_const.mul continuous_subtype_val).abs continuous_const).eventually_mem
      (by change |H.up.scale⁻¹*z.2.val| < H.fit.δ; rw [hz,mul_zero,abs_zero]; exact H.fit.pos)
  filter_upwards [small] with t ht
  let u : ↥(Ioc (-H.fit.radius) (1:ℝ)) := ⟨_,lt_of_le_of_lt
    (neg_le_neg H.fit.small) (abs_lt.mp ht).1,(abs_lt.mp ht).2.le.trans H.fit.unit⟩
  refine ⟨u,rfl,fun y => ?_⟩
  have hu : u.val = H.up.scale⁻¹*t.val := rfl
  rcases splitTime H.ratioPos t with ⟨v,hv⟩|⟨v,hv⟩
  · rw [← hv,J.left]
    have eq : u.val = -(v.val/H.down.scale) := by
      rw [hu,← hv]
      change H.up.scale⁻¹*(-(H.up.scale/H.down.scale)*v.val) = _
      have := H.up.pos
      have := H.down.pos
      field_simp
    have lt : v.val/H.down.scale < H.fit.δ := by
      have h : -H.fit.δ < u.val := (abs_lt.mp ht).1
      linarith
    let a : I := ⟨_,div_nonneg v.property.1 H.down.pos.le,lt.le.trans H.fit.unit⟩
    change H.fit.left.e (H.down.map (⟨y.val,y.property.1⟩,v)) = _
    rw [H.down.collar _ a v (mul_div_cancel₀ _ H.down.pos.ne').symm]
    exact H.fit.neg _ a u lt eq
  · rw [← hv,J.right]
    have eq : u.val = v.val/H.up.scale := by
      rw [hu,← hv]
      exact (div_eq_inv_mul _ _).symm
    have lt : v.val/H.up.scale < H.fit.δ := eq ▸ (show u.val < H.fit.δ from (abs_lt.mp ht).2)
    let a : I := ⟨_,div_nonneg v.property.1 H.up.pos.le,lt.le.trans H.fit.unit⟩
    change E.e (cut.j (H.up.map (⟨y.val,y.property.2⟩,v))) = _
    rw [H.up.collar _ a v (mul_div_cancel₀ _ H.up.pos.ne').symm]
    exact H.fit.posEq _ a u lt eq

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
open SmoothManifolds
def changeTime (p : H.common × I) : H.common × Time H.ratio :=
  (p.1,(H.clock p.1.val).interval p.2)

theorem changeEmb : IsEmbedding H.changeTime := by
  let := M.smooth.topologicalManifold.hausdorff
  letI : CompactSpace H.common := isCompact_iff_compactSpace.mp (H.cp.inter H.cq)
  have c : Continuous (fun z => (H.η z).val) := continuous_iff_continuousAt.mpr
    fun z => (continuous_apply (0 : Fin 1)).continuousAt.comp (H.smooth z).1
  have cc : Continuous H.changeTime := continuous_fst.prodMk
    (IsInducing.subtypeVal.continuous_iff.mpr
      ((H.leftTime.smoothBlend H.rightTime).continuous.comp
        (((continuous_const.sub c).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  apply (Continuous.isClosedEmbedding cc _).isEmbedding
  rintro ⟨x,t⟩ ⟨y,u⟩ eq
  have e : x = y := congrArg Prod.fst eq
  subst y
  exact Prod.ext rfl ((H.clock x.val).interval.injective (congrArg Prod.snd eq))

theorem changeOnto : Function.Surjective H.changeTime := by
  rintro ⟨x,t⟩
  exact ⟨(x,(H.clock x.val).interval.symm t),Prod.ext rfl
    ((H.clock x.val).interval.apply_symm_apply t)⟩

theorem changePlots (p) :
    matchesAt (pair (levelPlots M (H.P ∩ H.Q)) (ambient Subtype.val))
      (pair (levelPlots M (H.P ∩ H.Q)) (ambient Subtype.val)) H.changeTime p := by
  intro n s u t _
  apply and_congr_right
  intro h
  let y := fun z => 1 - (H.η (u z).1.val).val
  let v := fun z => (u z).2.val
  have hy₀ := RegularSlab.scalarPlot (S := M.smooth)
    (f := fun z => (H.η z).val) H.smooth (g := fun z => (u z).1.val) (s := s) (x := t) h
  have hy : ambient id s y t := realPair hy₀ hy₀ (g := fun p => 1-p.1) (by fun_prop)
  constructor
  · intro hv
    exact realPair hy (v := v) hv (H.leftTime.smoothBlend H.rightTime)
  · intro hv
    have back := realPair hy (v := fun z => (H.clock (u z).1.val).val (v z)) hv
      (H.leftTime.smoothInverse H.rightTime)
    change ambient id s (fun z => (H.clock (u z).1.val).inv
      ((H.clock (u z).1.val).val (v z))) t at back
    simp only [Profile.inv_apply] at back
    exact back

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

/-- Full regular cylinder over the common strip, including the seam. -/
theorem commonCylinder :
    ∃ m : H.common × I → W.X, IsEmbedding m ∧
      (∀ p, matchesAt (pair (levelPlots M (H.P ∩ H.Q)) (ambient Subtype.val))
        (charts W.smooth) m p) ∧
      range m = range H.downPart ∪ range H.upPart ∧
      (∀ y, m (y,0) = H.downPart (y,1)) ∧
      (∀ y, m (y,1) = H.upPart (y,1)) := by
  obtain ⟨J⟩ := H.band
  refine ⟨J.map ∘ H.changeTime,J.emb.comp H.changeEmb,?_,?_,?_,?_⟩
  · intro p n s f t h
    exact (H.changePlots p n s f t h).trans
      (H.bandRegular J _ n s (H.changeTime ∘ f) t rfl)
  · rw [range_comp,H.changeOnto.range_eq,image_univ]
    apply Subset.antisymm
    · rintro _ ⟨⟨y,t⟩,rfl⟩
      rcases splitTime H.ratioPos t with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact .inl ⟨_,(J.left y u).symm⟩
      · exact .inr ⟨_,(J.right y u).symm⟩
    · rintro _ (⟨⟨y,t⟩,rfl⟩|⟨⟨y,t⟩,rfl⟩)
      · exact ⟨_,J.left y t⟩
      · exact ⟨_,J.right y t⟩
  · intro y
    refine (congrArg J.map (show H.changeTime (y,0) = (y,before H.ratioPos 1) from
      Prod.ext rfl (Subtype.ext ?_))).trans (J.left y 1)
    exact (H.clock y.val).start.trans (mul_one _).symm
  · intro y
    refine (congrArg J.map (show H.changeTime (y,1) = (y,after H.ratioPos 1) from
      Prod.ext rfl (Subtype.ext ?_))).trans (J.right y 1)
    exact (H.clock y.val).finish
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
open Real
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem leftBand (y : H.common) (t : Time H.up.scale) (s : Time H.ratio)
    (eq : s.val = t.val) :
    J.map (y,s) = H.left.shift.band.map (⟨y.val,y.property.2⟩,t) := by
  rcases splitTime H.up.pos t with ⟨u,rfl⟩|⟨u,rfl⟩
  · let v : I := ⟨H.down.scale*u.val,mul_nonneg H.down.pos.le u.property.1,
      (mul_le_of_le_one_right H.down.pos.le u.property.2).trans (by linarith [H.down.small])⟩
    have e : s = before H.ratioPos v := by
      apply Subtype.ext
      rw [eq]
      change -H.up.scale*u.val = -(H.up.scale/H.down.scale)*(H.down.scale*u.val)
      have := H.down.pos
      field_simp
    rw [e,J.left,H.left.shift.band.left]
    unfold downPart
    simp only [Function.comp_apply,Prod.map_apply,id_eq]
    rw [H.down.collar _ u v rfl]
  · rw [show s = after H.ratioPos u from Subtype.ext eq,J.right,H.left.shift.band.right]
    rfl

theorem rightBand (y : H.common) (t : Time H.down.scale) (s : Time H.ratio)
    (eq : s.val = -H.ratio*t.val) :
    J.map (y,s) = H.right.shift.band.map (⟨y.val,y.property.1⟩,t) := by
  rcases splitTime H.down.pos t with ⟨u,rfl⟩|⟨u,rfl⟩
  · let v : I := ⟨H.up.scale*u.val,mul_nonneg H.up.pos.le u.property.1,
      (mul_le_of_le_one_right H.up.pos.le u.property.2).trans (by linarith [H.up.small])⟩
    have e : s = after H.ratioPos v := by
      apply Subtype.ext
      rw [eq]
      change -(H.up.scale/H.down.scale)*(-H.down.scale*u.val) = H.up.scale*u.val
      have := H.down.pos
      field_simp
    rw [e,J.right,H.right.shift.band.left]
    unfold upPart
    simp only [Function.comp_apply,Prod.map_apply,id_eq]
    rw [H.up.collar _ u v rfl]
  · rw [show s = before H.ratioPos u from Subtype.ext eq,J.left,H.right.shift.band.right]
    rfl

theorem leftProfile (y : H.common) (hw : 1 ≤ H.w.val y.val) (t : I) :
    J.map (y,H.leftTime.interval t) =
      H.first.e (H.down.map (⟨y.val,y.property.1⟩,unitInterval.symm t)) := by
  let v := unitInterval.symm t
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  rcases le_total v.val H.down.scale with h|h
  · let u : I := ⟨v.val/H.down.scale,div_nonneg v.property.1 H.down.pos.le,
      (div_le_one H.down.pos).mpr h⟩
    change _ = H.left.shift.map (H.down.map (p,v))
    rw [H.down.collar p u v (mul_div_cancel₀ _ H.down.pos.ne').symm]
    refine (H.leftBand J y _ _ ?_).trans (H.left.shift.slide q u).symm
    change advance H.left.b (1,H.ratio*(t.val-1)) =
      advance H.left.b (H.w.val y.val,-H.up.scale*(v.val/H.down.scale))
    have e : H.ratio*(t.val-1) = -H.up.scale*(v.val/H.down.scale) := by
      change H.up.scale/H.down.scale*(t.val-1) = -H.up.scale*((1-t.val)/H.down.scale)
      ring
    simp only [e,advance,smoothTransition.one_of_one_le hw,
      smoothTransition.one_of_one_le (le_refl (1:ℝ))]
  · change _ = H.left.shift.map (H.down.map (p,v))
    rw [H.leftTail p v h]
    refine (congrArg J.map (show (y,H.leftTime.interval t) = (y,before H.ratioPos v) from
      Prod.ext rfl (Subtype.ext ?_))).trans (J.left y v)
    change advance H.left.b (1,H.ratio*(t.val-1)) = -H.ratio*v.val
    have e : H.ratio*(t.val-1) = -H.ratio*v.val := by
      change _ = -H.ratio*(1-t.val)
      ring
    rw [e]
    have r : H.ratio*H.down.scale = H.up.scale := div_mul_cancel₀ _ H.down.pos.ne'
    exact advance_fixed H.left.hb _ _ (.inr (by
      linarith [mul_le_mul_of_nonneg_left h H.ratioPos.le,H.left.ba]))

theorem rightProfile (y : H.common) (hw : 1 ≤ H.v.val y.val) (t : I) :
    J.map (y,H.rightTime.interval t) =
      H.second.e (H.up.map (⟨y.val,y.property.2⟩,t)) := by
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  have e : 1/H.ratio*(1-t.val-1) = -H.down.scale*(t.val/H.up.scale) := by
    rw [ratio,one_div,inv_div]
    ring
  change _ = H.right.shift.map (H.up.map (q,t))
  rcases le_total t.val H.up.scale with h|h
  · let u : I := ⟨t.val/H.up.scale,div_nonneg t.property.1 H.up.pos.le,
      (div_le_one H.up.pos).mpr h⟩
    rw [H.up.collar q u t (mul_div_cancel₀ _ H.up.pos.ne').symm]
    refine (H.rightBand J y _ _ ?_).trans (H.right.shift.slide p u).symm
    change -H.ratio * advance H.right.b (1,1/H.ratio*(1-t.val-1)) =
      -H.ratio * advance H.right.b (H.v.val y.val,-H.down.scale*(t.val/H.up.scale))
    simp only [e,advance,smoothTransition.one_of_one_le hw,
      smoothTransition.one_of_one_le (le_refl (1:ℝ))]
  · rw [H.rightTail q t h]
    refine (congrArg J.map (show (y,H.rightTime.interval t) = (y,after H.ratioPos t) from
      Prod.ext rfl (Subtype.ext ?_))).trans (J.right y t)
    change -H.ratio * advance H.right.b (1,1/H.ratio*(1-t.val-1)) = t.val
    have h' : 1 ≤ t.val/H.up.scale := (one_le_div H.up.pos).mpr h
    rw [e,advance_fixed H.right.hb _ _ (.inr (by
      linarith [mul_le_mul_of_nonneg_left h' H.down.pos.le,H.right.ba])),ratio]
    have := H.up.pos
    have := H.down.pos
    field_simp

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem agreeLeft (y : H.common) (h : 2/3 ≤ (H.η y.val).val) (t : I) :
    J.map (H.changeTime (y,t)) =
      H.first.e (H.down.map (⟨y.val,y.property.1⟩,unitInterval.symm t)) := by
  have hw : 1 ≤ H.w.val y.val := by rw [H.leftWt]; linarith
  refine (congrArg J.map (show H.changeTime (y,t) = (y,H.leftTime.interval t) from
    Prod.ext rfl (Subtype.ext ?_))).trans (H.leftProfile J y hw t)
  exact H.leftTime.blendLeft H.rightTime (show 1-(H.η y.val).val ≤ 1/3 by linarith) t.val

theorem agreeRight (y : H.common) (h : (H.η y.val).val ≤ 1/3) (t : I) :
    J.map (H.changeTime (y,t)) =
      H.second.e (H.up.map (⟨y.val,y.property.2⟩,t)) := by
  have hw : 1 ≤ H.v.val y.val := by rw [H.rightWt]; linarith
  refine (congrArg J.map (show H.changeTime (y,t) = (y,H.rightTime.interval t) from
    Prod.ext rfl (Subtype.ext ?_))).trans (H.rightProfile J y hw t)
  exact H.leftTime.blendRight H.rightTime (show 2/3 ≤ 1-(H.η y.val).val by linarith) t.val

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

def leftColumn (y : H.common) (t : I) :=
  H.first.e (H.down.map (⟨y.val,y.property.1⟩,t))

def rightColumn (y : H.common) (t : I) :=
  H.second.e (H.up.map (⟨y.val,y.property.2⟩,t))

def column (y : H.common) (t : I) := J.map (H.changeTime (y,t))

theorem leftColumnSub (y : H.common) (t : I) :
    H.leftColumn y t ∈ range (fun s => J.map (y,s)) := by
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  change H.left.shift.map (H.down.map (p,t)) ∈ _
  rcases le_total t.val H.down.scale with h|h
  · let u : I := ⟨t.val/H.down.scale,div_nonneg t.property.1 H.down.pos.le,
      (div_le_one H.down.pos).mpr h⟩
    rw [H.down.collar p u t (mul_div_cancel₀ _ H.down.pos.ne').symm]
    let m := movedTime H.up.pos H.left.hb H.left.ba (H.w.val y.val) u
    have le : H.up.scale ≤ H.ratio := (le_div_iff₀ H.down.pos).mpr
      (mul_le_of_le_one_right H.up.pos.le (by linarith [H.down.small]))
    let s : Time H.ratio := ⟨m.val,(neg_le_neg le).trans m.property.1,m.property.2⟩
    exact ⟨s,(H.leftBand J y m s rfl).trans (H.left.shift.slide q u).symm⟩
  · rw [H.leftTail p t h]
    exact ⟨_,J.left y t⟩

theorem rightColumnSub (y : H.common) (t : I) :
    H.rightColumn y t ∈ range (fun s => J.map (y,s)) := by
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  change H.right.shift.map (H.up.map (q,t)) ∈ _
  rcases le_total t.val H.up.scale with h|h
  · let u : I := ⟨t.val/H.up.scale,div_nonneg t.property.1 H.up.pos.le,
      (div_le_one H.up.pos).mpr h⟩
    rw [H.up.collar q u t (mul_div_cancel₀ _ H.up.pos.ne').symm]
    let m := movedTime H.down.pos H.right.hb H.right.ba (H.v.val y.val) u
    have lo : -H.ratio ≤ -H.ratio*m.val := by
      simpa using mul_le_mul_of_nonpos_left m.property.2 (neg_nonpos.mpr H.ratioPos.le)
    have hi : -H.ratio*m.val ≤ 1 := by
      have e : H.ratio*H.down.scale = H.up.scale := div_mul_cancel₀ _ H.down.pos.ne'
      linarith [mul_le_mul_of_nonpos_left m.property.1 (neg_nonpos.mpr H.ratioPos.le),H.up.small]
    let s : Time H.ratio := ⟨_,lo,hi⟩
    exact ⟨s,(H.rightBand J y m s rfl).trans (H.right.shift.slide p u).symm⟩
  · rw [H.rightTail q t h]
    exact ⟨_,J.right y t⟩

theorem columnRange (y : H.common) :
    range (H.column J y) = range (H.leftColumn y) ∪ range (H.rightColumn y) := by
  have eq : range (H.column J y) = range (fun s => J.map (y,s)) := by
    change range ((fun s => J.map (y,s)) ∘ (H.clock y.val).interval) = _
    rw [range_comp,(H.clock y.val).interval.surjective.range_eq,image_univ]
  rw [eq]
  refine Subset.antisymm ?_ (union_subset (by
    rintro _ ⟨t,rfl⟩; exact H.leftColumnSub J y t) (by
    rintro _ ⟨t,rfl⟩; exact H.rightColumnSub J y t))
  rintro _ ⟨u,rfl⟩
  rcases le_total (1/3:ℝ) (H.η y.val).val with h|h
  · have hw : 1 ≤ H.w.val y.val := by rw [H.leftWt]; linarith
    obtain ⟨t,rfl⟩ := H.leftTime.interval.surjective u
    exact .inl ⟨_,(H.leftProfile J y hw t).symm⟩
  · have hw : 1 ≤ H.v.val y.val := by rw [H.rightWt]; linarith
    obtain ⟨t,rfl⟩ := H.rightTime.interval.surjective u
    exact .inr ⟨_,(H.rightProfile J y hw t).symm⟩

theorem relocatedLeft (y : H.common) (t : I) :
    H.leftColumn y t = (Relocate.trace D H.first).cyl
      (H.bottom.coord ⟨y.val,y.property.1⟩,unitInterval.symm t) := by
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  exact (Relocate.onBody (E := E.restrict cut.left) (J := H.first) (H.down.map (p,t))).symm.trans
    (congrArg (Relocate.move _ H.first) (congrFun H.downEq (p,t)))

theorem relocatedRight (y : H.common) (t : I) :
    H.rightColumn y t = (Relocate.trace G H.second).cyl
      (H.top.coord ⟨y.val,y.property.2⟩,t) := by
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  exact (Relocate.onBody (E := E.restrict cut.right) (J := H.second) (H.up.map (q,t))).symm.trans
    (congrArg (Relocate.move _ H.second) (congrFun H.upEq (q,t)))

end Absorption.Pair
namespace Absorption
section Extension
variable {Y Z : Body.{0} (d+1)}
  {F : Face Y M} {F' : Face Z M} {e₀ : Y.X → W.X} {e₁ : Z.X → W.X}
  {S T : ProductRegion W.X} {Q : Set M.X}
  {m : Coordinates (W := W) F e₀ S} {n : Coordinates (W := W) F' e₁ T}
variable {P : Set M.X} {k : Exterior n Q} {w : Weight M Q}
  {e : Y.X → W.X} {i : Z.X → W.X} {δ : ℝ}
  (A : Enlarged m k w e i δ)

theorem Enlarged.collarPreimage (q : ↥Q) (t : I) :
    ∃ u : I, A.shift.map (m.map (q.val,u)) = e (m.map (q.val,t)) := by
  have le : (before k.pos t).val ≤ Real.smoothTransition (w.val q.val) :=
    le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k.pos.le) t.property.1)
      (Real.smoothTransition.nonneg _)
  obtain ⟨u,hu⟩ := (moved_range k.pos A.hb A.ba _ _).mpr le
  refine ⟨u,(A.shift.slide q u).trans ?_⟩
  exact (congrArg (fun s => A.shift.band.map (q,s)) hu).trans (A.shift.band.left q t)

theorem Enlarged.borrowPreimage (ei : IsEmbedding i)
    (meet : ∀ x y, e x = i y ↔ ∃ z, F.map z = x ∧ F'.map z = y)
    (q : ↥Q) (t : I) (mem : i (k.map (q,t)) ∈ range A.shift.map) :
    ∃ u : I, A.shift.map (m.map (q.val,u)) = i (k.map (q,t)) := by
  have le : t.val ≤ Real.smoothTransition (w.val q.val) := by
    rw [A.shift.image] at mem
    rcases mem with ⟨x,hx⟩|⟨p,hp,he⟩
    · obtain ⟨z,_,hz⟩ := (meet _ _).mp hx
      obtain ⟨rfl,_⟩ := k.meets _ _ _ hz.symm
      exact Real.smoothTransition.nonneg _
    · obtain rfl : p = (q,t) := k.emb.injective (ei.injective he)
      exact hp
  obtain ⟨u,hu⟩ := (moved_range k.pos A.hb A.ba (w.val q.val) (after k.pos t)).mpr le
  refine ⟨u,(A.shift.slide q u).trans ?_⟩
  exact (congrArg (fun s => A.shift.band.map (q,s)) hu).trans (A.shift.band.right q t)

theorem Enlarged.capture (ei : IsEmbedding i)
    (meet : ∀ x y, e x = i y ↔ ∃ z, F.map z = x ∧ F'.map z = y)
    (d : Exterior m P)
    (tail : ∀ p t, d.scale ≤ (t : I).val → A.shift.map (d.map (p,t)) = e (d.map (p,t)))
    (p : ↥P) (q : ↥Q) (same : p.val = q.val)
    (x : W.X) (mem : x ∈ range A.shift.map)
    (hx : (∃ t, e (d.map (p,t)) = x) ∨ (∃ t, i (k.map (q,t)) = x)) :
    ∃ t, A.shift.map (d.map (p,t)) = x := by
  suffices h : (∃ t, A.shift.map (d.map (p,t)) = x) ∨
      (∃ u, A.shift.map (m.map (q.val,u)) = x) by
    rcases h with a|⟨u,hu⟩
    · exact a
    let t : I := ⟨d.scale*u.val,mul_nonneg d.pos.le u.property.1,
      (mul_le_of_le_one_right d.pos.le u.property.2).trans (by linarith [d.small])⟩
    exact ⟨t,by rw [d.collar p u t rfl,same]; exact hu⟩
  rcases hx with ⟨t,rfl⟩|⟨t,rfl⟩
  · rcases le_total d.scale t.val with h|h
    · exact .inl ⟨t,tail p t h⟩
    let u : I := ⟨t.val/d.scale,div_nonneg t.property.1 d.pos.le,(div_le_one d.pos).mpr h⟩
    rw [d.collar p u t (mul_div_cancel₀ _ d.pos.ne').symm,same]
    exact .inr (A.collarPreimage q u)
  · exact .inr (A.borrowPreimage ei meet q t mem)

end Extension
end Absorption
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem captureLeft (y : H.common) (t : Time H.ratio)
    (h : J.map (y,t) ∈ range H.first.e) :
    J.map (y,t) ∈ range (H.leftColumn y) := by
  apply H.left.capture (E.restrict cut.right).emb H.fit.meet H.down H.leftTail
    ⟨y.val,y.property.1⟩ ⟨y.val,y.property.2⟩ rfl _ h
  rcases splitTime H.ratioPos t with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact .inl ⟨u,(J.left y u).symm⟩
  · exact .inr ⟨u,(J.right y u).symm⟩

theorem captureRight (y : H.common) (t : Time H.ratio)
    (h : J.map (y,t) ∈ range H.second.e) :
    J.map (y,t) ∈ range (H.rightColumn y) := by
  apply H.right.capture H.fit.left.emb
    (fun x y => eq_comm.trans ((H.fit.meet y x).trans (exists_congr fun _ => and_comm)))
    H.up H.rightTail ⟨y.val,y.property.2⟩ ⟨y.val,y.property.1⟩ rfl _ h
  rcases splitTime H.ratioPos t with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact .inr ⟨u,(J.left y u).symm⟩
  · exact .inl ⟨u,(J.right y u).symm⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem clearBand (i : Fin (r+s)) : Disjoint (range J.map) (range (H.disk i)) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨y,t⟩,rfl⟩ ⟨w,eq⟩
  cases i using Fin.addCases with
  | left i =>
    rw [disk,Fin.append_left] at eq
    have mem : J.map (y,t) ∈ range H.first.e := by
      rw [← eq,← Relocate.region D H.first]
      exact .inr (mem_iUnion.mpr ⟨i,w,rfl⟩)
    obtain ⟨u,hu⟩ := H.captureLeft J y t mem
    rw [H.relocatedLeft] at hu
    obtain ⟨v,hv,_⟩ := ((Relocate.trace D H.first).glue i _ w).mp (hu.trans eq.symm)
    exact H.bottom.noFoot ⟨y.val,y.property.1⟩
      (mem_iUnion.mpr ⟨i,v,(congrArg Prod.fst hv).symm⟩)
  | right i =>
    rw [disk,Fin.append_right,← H.rightUnchanged i] at eq
    have mem : J.map (y,t) ∈ range H.second.e := by
      rw [← eq,← Relocate.region G H.second]
      exact .inr (mem_iUnion.mpr ⟨i,w,rfl⟩)
    obtain ⟨u,hu⟩ := H.captureRight J y t mem
    rw [H.relocatedRight] at hu
    obtain ⟨v,hv,_⟩ := ((Relocate.trace G H.second).glue i _ w).mp (hu.trans eq.symm)
    exact H.top.noFoot ⟨y.val,y.property.2⟩
      (mem_iUnion.mpr ⟨i,v,(congrArg Prod.fst hv).symm⟩)
end Absorption.Pair
namespace Absorption
section Extension
variable {Y Z : Body.{0} (d+1)}
  {F : Face Y M} {F' : Face Z M} {e₀ : Y.X → W.X} {e₁ : Z.X → W.X}
  {S T : ProductRegion W.X} {Q : Set M.X}
  {m : Coordinates (W := W) F e₀ S} {n : Coordinates (W := W) F' e₁ T}
variable {P : Set M.X} {k : Exterior n Q} {w : Weight M Q}
  {e : Y.X → W.X} {i : Z.X → W.X} {δ : ℝ}
  (A : Enlarged m k w e i δ)

theorem Enlarged.offStrip (d : Exterior m P)
    (tail : ∀ p t, d.scale ≤ (t : I).val → A.shift.map (d.map (p,t)) = e (d.map (p,t)))
    (p : ↥P) (h : p.val ∉ Q) (t : I) :
    A.shift.map (d.map (p,t)) = e (d.map (p,t)) := by
  rcases le_total d.scale t.val with b|b
  · exact tail p t b
  let u : I := ⟨t.val/d.scale,div_nonneg t.property.1 d.pos.le,(div_le_one d.pos).mpr b⟩
  rw [d.collar p u t (mul_div_cancel₀ _ d.pos.ne').symm]
  apply A.shift.fixed
  rintro ⟨⟨q,v⟩,eq⟩
  have e : (q.val,v) = (p.val,u) := m.emb.injective eq
  have he : q.val = p.val := congrArg Prod.fst e
  exact h (he ▸ q.property)

theorem Enlarged.ownColumn (d : Exterior m P)
    (tail : ∀ p t, d.scale ≤ (t : I).val → A.shift.map (d.map (p,t)) = e (d.map (p,t)))
    (p : ↥P) (t : I) :
    ∃ u, A.shift.map (d.map (p,u)) = e (d.map (p,t)) := by
  by_cases h : p.val ∈ Q
  · rcases le_total d.scale t.val with b|b
    · exact ⟨t,tail p t b⟩
    let u : I := ⟨t.val/d.scale,div_nonneg t.property.1 d.pos.le,(div_le_one d.pos).mpr b⟩
    obtain ⟨v,hv⟩ := A.collarPreimage ⟨p.val,h⟩ u
    let s : I := ⟨d.scale*v.val,mul_nonneg d.pos.le v.property.1,
      (mul_le_of_le_one_right d.pos.le v.property.2).trans (by linarith [d.small])⟩
    exact ⟨s,by
      rw [d.collar p u t (mul_div_cancel₀ _ d.pos.ne').symm,d.collar p v s rfl]
      exact hv⟩
  exact ⟨t,A.offStrip d tail p h t⟩

end Extension
end Absorption
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

/-- Every intersection of the enlarged bodies comes from at least
one of the two distinguished product strips. -/
theorem intersection {x : W.X} (l : x ∈ range H.first.e) (r : x ∈ range H.second.e) :
    x ∈ range (H.first.e ∘ H.down.map) ∨ x ∈ range (H.second.e ∘ H.up.map) := by
  have lower (p : ↥H.P) t (e : H.fit.left.e (H.down.map (p,t)) = x) :
      x ∈ range (H.first.e ∘ H.down.map) := by
    obtain ⟨u,hu⟩ := H.left.ownColumn H.down H.leftTail p t
    exact ⟨(p,u),hu.trans e⟩
  have upper (q : ↥H.Q) t (e : (E.restrict cut.right).e (H.up.map (q,t)) = x) :
      x ∈ range (H.second.e ∘ H.up.map) := by
    obtain ⟨u,hu⟩ := H.right.ownColumn H.up H.rightTail q t
    exact ⟨(q,u),hu.trans e⟩
  change x ∈ range H.left.shift.map at l
  change x ∈ range H.right.shift.map at r
  rw [H.left.shift.image] at l
  rw [H.right.shift.image] at r
  rcases l with ⟨a,ha⟩|⟨⟨q,t⟩,_,eq⟩
  · rcases r with ⟨b,hb⟩|⟨⟨p,t⟩,_,eq⟩
    · obtain ⟨y,rfl,rfl⟩ := (H.fit.meet a b).mp (ha.trans hb.symm)
      rcases (show y ∈ interior H.P ∪ interior H.Q by rw [H.cover]; trivial) with hp|hq
      · exact .inl (lower ⟨y,interior_subset hp⟩ 0 (by rw [H.down.zero]; exact ha))
      · exact .inr (upper ⟨y,interior_subset hq⟩ 0 (by rw [H.up.zero]; exact hb))
    · exact .inl (lower p t eq)
  · exact .inr (upper q t eq)

theorem transferLeft (p : ↥H.P) (hp : p.val ∉ H.Q) (t : I) :
    H.first.e (H.down.map (p,t)) ∈ range H.second.e := by
  have hw : H.w.val p.val = 0 := Classical.byContradiction fun ne =>
    hp (interior_subset (H.w.small (subset_closure ne)))
  have hv : 1 ≤ H.v.val p.val := by rw [H.rightWt]; linarith [H.leftWt p.val]
  change H.left.shift.map _ ∈ range H.right.shift.map
  rw [H.left.offStrip H.down H.leftTail p hp t,H.right.shift.image]
  exact .inr ⟨(p,t),show t.val ≤ Real.smoothTransition (H.v.val p.val) by
    rw [Real.smoothTransition.one_of_one_le hv]; exact t.property.2,rfl⟩

theorem transferRight (q : ↥H.Q) (hq : q.val ∉ H.P) (t : I) :
    H.second.e (H.up.map (q,t)) ∈ range H.first.e := by
  have hv : H.v.val q.val = 0 := Classical.byContradiction fun ne =>
    hq (interior_subset (H.v.small (subset_closure ne)))
  have hw : 1 ≤ H.w.val q.val := by rw [H.leftWt]; linarith [H.rightWt q.val]
  change H.right.shift.map _ ∈ range H.left.shift.map
  rw [H.right.offStrip H.up H.rightTail q hq t,H.left.shift.image]
  exact .inr ⟨(q,t),show t.val ≤ Real.smoothTransition (H.w.val q.val) by
    rw [Real.smoothTransition.one_of_one_le hw]; exact t.property.2,rfl⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
def earlierBody := range H.first.e \ range (H.first.e ∘ H.down.map)
def laterBody := range H.second.e \ range (H.second.e ∘ H.up.map)

variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem partsDisjoint :
    Disjoint H.earlierBody H.laterBody ∧ Disjoint H.earlierBody (range J.map) ∧
      Disjoint H.laterBody (range J.map) := by
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro x l r
    exact (H.intersection l.1 r.1).elim l.2 r.2
  · rintro _ h ⟨⟨y,t⟩,rfl⟩
    obtain ⟨u,hu⟩ := H.captureLeft J y t h.1
    exact h.2 ⟨(⟨y.val,y.property.1⟩,u),hu⟩
  · rintro _ h ⟨⟨y,t⟩,rfl⟩
    obtain ⟨u,hu⟩ := H.captureRight J y t h.1
    exact h.2 ⟨(⟨y.val,y.property.2⟩,u),hu⟩

theorem partsCover : H.earlierBody ∪ H.laterBody ∪ range J.map = range E.e := by
  rw [← H.coverBody]
  apply Subset.antisymm
  · rintro x ((l|r)|⟨⟨y,t⟩,rfl⟩)
    · exact .inl l.1
    · exact .inr r.1
    obtain ⟨u,rfl⟩ := (H.clock y.val).interval.surjective t
    have h := (H.columnRange J y).subset (mem_range_self u)
    rcases h with ⟨v,hv⟩|⟨v,hv⟩
    · exact .inl ⟨_,hv⟩
    · exact .inr ⟨_,hv⟩
  intro x hx
  by_cases hj : x ∈ range J.map
  · exact .inr hj
  left
  have dl (p : ↥H.P) (t : I) (e : H.first.e (H.down.map (p,t)) = x) : p.val ∉ H.Q := by
    intro h
    obtain ⟨u,hu⟩ := H.leftColumnSub J ⟨p.val,p.property,h⟩ t
    exact hj ⟨_,hu.trans e⟩
  have dr (q : ↥H.Q) (t : I) (e : H.second.e (H.up.map (q,t)) = x) : q.val ∉ H.P := by
    intro h
    obtain ⟨u,hu⟩ := H.rightColumnSub J ⟨q.val,h,q.property⟩ t
    exact hj ⟨_,hu.trans e⟩
  have sep (l : x ∈ range (H.first.e ∘ H.down.map))
      (r : x ∈ range (H.second.e ∘ H.up.map)) : False := by
    obtain ⟨⟨p,t⟩,el⟩ := l
    obtain ⟨⟨q,u⟩,er⟩ := r
    have hp := dl p t el
    have hq := dr q u er
    have eq : H.left.shift.map (H.down.map (p,t)) = H.right.shift.map (H.up.map (q,u)) :=
      el.trans er.symm
    rw [H.left.offStrip H.down H.leftTail p hp t,H.right.offStrip H.up H.rightTail q hq u] at eq
    obtain ⟨z,a,b⟩ := (H.fit.meet _ _).mp eq
    have e := (H.down.meets p t z a.symm).2.trans (H.up.meets q u z b.symm).2.symm
    exact hp (e.symm ▸ q.property)
  rcases hx with l|r
  · by_cases h : x ∈ range (H.first.e ∘ H.down.map)
    · refine .inr ⟨?_,sep h⟩
      obtain ⟨⟨p,t⟩,e⟩ := h
      exact (show H.first.e (H.down.map (p,t)) = x from e) ▸ H.transferLeft p (dl p t e) t
    exact .inl ⟨l,h⟩
  · by_cases h : x ∈ range (H.second.e ∘ H.up.map)
    · refine .inl ⟨?_,fun l => sep l h⟩
      obtain ⟨⟨q,t⟩,e⟩ := h
      exact (show H.second.e (H.up.map (q,t)) = x from e) ▸ H.transferRight q (dr q t e) t
    exact .inr ⟨r,h⟩
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

theorem downEqFirst (p : ↥H.P) (t : I) :
    H.first.e (H.down.map (p,t)) = (Relocate.trace D H.first).cyl
      (H.bottom.coord p,unitInterval.symm t) :=
  (Relocate.onBody (E := E.restrict cut.left) (J := H.first) (H.down.map (p,t))).symm.trans
    (congrArg (Relocate.move _ H.first) (congrFun H.downEq (p,t)))

theorem upEqSecond (q : ↥H.Q) (t : I) :
    H.second.e (H.up.map (q,t)) = (Relocate.trace G H.second).cyl (H.top.coord q,t) :=
  (Relocate.onBody (E := E.restrict cut.right) (J := H.second) (H.up.map (q,t))).symm.trans
    (congrArg (Relocate.move _ H.second) (congrFun H.upEq (q,t)))

theorem earlierIff (z : D.T.N.X) (t : I) :
    (Relocate.trace D H.first).cyl (z,t) ∈ H.earlierBody ↔ z ∉ range H.bottom.coord := by
  constructor
  · rintro h ⟨p,rfl⟩
    exact h.2 ⟨(p,unitInterval.symm t),by
      rw [Function.comp_apply,H.downEqFirst,unitInterval.symm_symm]⟩
  · intro hz
    refine ⟨?_,?_⟩
    · rw [← Relocate.region D H.first]
      exact .inl (mem_range_self _)
    rintro ⟨⟨p,u⟩,e⟩
    exact hz ⟨p,congrArg Prod.fst ((Relocate.trace D H.first).cylinder.injective
      ((H.downEqFirst p u).symm.trans e))⟩

theorem laterIff (z : G.T.N.X) (t : I) :
    (Relocate.trace G H.second).cyl (z,t) ∈ H.laterBody ↔ z ∉ range H.top.coord := by
  constructor
  · rintro h ⟨q,rfl⟩
    exact h.2 ⟨(q,t),H.upEqSecond q t⟩
  · intro hz
    refine ⟨?_,?_⟩
    · rw [← Relocate.region G H.second]
      exact .inl (mem_range_self _)
    rintro ⟨⟨q,u⟩,e⟩
    exact hz ⟨q,congrArg Prod.fst ((Relocate.trace G H.second).cylinder.injective
      ((H.upEqSecond q u).symm.trans e))⟩

theorem earlierDisk (i : Fin r) (w) : H.disk (i.castAdd s) w ∈ H.earlierBody := by
  rw [disk,Fin.append_left]
  refine ⟨?_,?_⟩
  · rw [← Relocate.region D H.first]
    exact .inr (mem_iUnion.mpr ⟨i,w,rfl⟩)
  rintro ⟨⟨p,t⟩,e⟩
  obtain ⟨v,hv,_⟩ := ((Relocate.trace D H.first).glue i _ w).mp
    ((H.downEqFirst p t).symm.trans e)
  exact H.bottom.noFoot p (mem_iUnion.mpr ⟨i,v,(congrArg Prod.fst hv).symm⟩)

theorem laterDisk (i : Fin s) (w) : H.disk (i.natAdd r) w ∈ H.laterBody := by
  rw [disk,Fin.append_right,← H.rightUnchanged]
  refine ⟨?_,?_⟩
  · rw [← Relocate.region G H.second]
    exact .inr (mem_iUnion.mpr ⟨i,w,rfl⟩)
  rintro ⟨⟨q,t⟩,e⟩
  obtain ⟨v,hv,_⟩ := ((Relocate.trace G H.second).glue i _ w).mp
    ((H.upEqSecond q t).symm.trans e)
  exact H.top.noFoot q (mem_iUnion.mpr ⟨i,v,(congrArg Prod.fst hv).symm⟩)
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

/-- The three families use disjoint spatial indices. -/
def IsLine (u : I → W.X) : Prop :=
  (∃ z ∉ range H.bottom.coord, u = fun t => (Relocate.trace D H.first).cyl (z,t)) ∨
  (∃ z ∉ range H.top.coord, u = fun t => (Relocate.trace G H.second).cyl (z,t)) ∨
  (∃ y, u = H.column J y)

theorem uniqueTime {u v : I → W.X} (hu : H.IsLine J u) (hv : H.IsLine J v)
    {t s : I} (eq : u t = v s) : u = v ∧ t = s := by
  obtain ⟨a,b,c⟩ := H.partsDisjoint J
  have le (z) (hz : z ∉ range H.bottom.coord) (t) := (H.earlierIff z t).mpr hz
  have ri (z) (hz : z ∉ range H.top.coord) (t) := (H.laterIff z t).mpr hz
  have mid (y t) : H.column J y t ∈ range J.map := mem_range_self _
  rcases hu with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨x,rfl⟩ <;>
    rcases hv with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩|⟨y,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Relocate.trace D H.first).cylinder.injective eq)
    exact ⟨rfl,rfl⟩
  · dsimp only at eq; exact (disjoint_left.mp a (le x hx t) (eq.symm ▸ ri y hy s)).elim
  · dsimp only at eq; exact (disjoint_left.mp b (le x hx t) (eq.symm ▸ mid y s)).elim
  · dsimp only at eq; exact (disjoint_left.mp a (le y hy s) (eq ▸ ri x hx t)).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Relocate.trace G H.second).cylinder.injective eq)
    exact ⟨rfl,rfl⟩
  · dsimp only at eq; exact (disjoint_left.mp c (ri x hx t) (eq.symm ▸ mid y s)).elim
  · dsimp only at eq; exact (disjoint_left.mp b (le y hy s) (eq ▸ mid x t)).elim
  · dsimp only at eq; exact (disjoint_left.mp c (ri y hy s) (eq ▸ mid x t)).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (H.changeEmb.injective (J.emb.injective eq))
    exact ⟨rfl,rfl⟩

theorem leftBase {z x} (eq : D.T.cyl (z,0) = (E.restrict cut.left).e (L.incoming.map x)) :
    (Relocate.trace D H.first).cyl (z,0) = E.e (C.incoming.map x) := by
  refine (congrArg (Relocate.move _ H.first) eq).trans ?_
  rw [Relocate.onBody]
  exact (H.leftFix _ (.inl (mem_range_self _))).trans (congrArg E.e (congrFun cut.base _))

theorem commonBase (y : H.common) : H.column J y 0 =
    E.e (C.incoming.map (H.x ⟨y.val,y.property.1⟩)) := by
  let p : ↥H.P := ⟨y.val,y.property.1⟩
  have h := congrFun H.downEq (p,1)
  change (E.restrict cut.left).e (H.down.map (p,1)) = H.bottom.map (p,unitInterval.symm 1) at h
  rw [unitInterval.symm_one] at h
  have e := (E.restrict cut.left).emb.injective (h.trans (H.bottom.lower p))
  refine (congrArg J.map (show H.changeTime (y,0) = (y,before H.ratioPos 1) from
    Prod.ext rfl (Subtype.ext ((H.clock y.val).start.trans (mul_one _).symm)))).trans
      ((J.left y 1).trans ?_)
  change H.fit.left.e (H.down.map (p,1)) = _
  rw [e,H.fit.fixed _ (.inl (mem_range_self _))]
  exact congrArg E.e (congrFun cut.base _)

theorem lineExists (x : A.X) : ∃ u, H.IsLine J u ∧ u 0 = E.e (C.incoming.map x) := by
  have low : (E.restrict cut.left).e (L.incoming.map x) ∈ D.T.low := by
    rw [D.low]; exact mem_range_self x
  obtain ⟨z,hz⟩ := low
  by_cases l : z ∈ range H.bottom.coord
  · obtain ⟨p,rfl⟩ := l
    have ex : H.x p = x := D.incoming.injective ((H.bottom.lower p).symm.trans hz)
    subst x
    by_cases h : p.val ∈ H.Q
    · exact ⟨_,.inr (.inr ⟨⟨p.val,p.property,h⟩,rfl⟩),H.commonBase J _⟩
    have lo : (E.restrict cut.right).e (R.incoming.map p.val) ∈ G.T.low := by
      rw [G.low]; exact mem_range_self _
    obtain ⟨v,hv⟩ := lo
    have out : v ∉ range H.top.coord := by
      rintro ⟨q,rfl⟩
      have e : q.val = p.val := G.incoming.injective ((H.top.lower q).symm.trans hv)
      exact h (e ▸ q.property)
    refine ⟨_,.inr (.inl ⟨v,out,rfl⟩),?_⟩
    refine (congrArg (Relocate.move _ H.second) hv).trans ?_
    rw [Relocate.onBody]
    exact H.lowerOutside h (H.pred p).2
  exact ⟨_,.inl ⟨z,l,rfl⟩,H.leftBase hz⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

def cylinder (p : A.X × I) := (H.lineExists J p.1).choose p.2

theorem cylinderBase (x : A.X) : H.cylinder J (x,0) = E.e (C.incoming.map x) :=
  (H.lineExists J x).choose_spec.2

theorem cylinderLine (x : A.X) : H.IsLine J (fun t => H.cylinder J (x,t)) :=
  (H.lineExists J x).choose_spec.1

theorem cylinderInjective : Function.Injective (H.cylinder J) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ h
  obtain ⟨e,rfl⟩ := H.uniqueTime J (H.cylinderLine J x) (H.cylinderLine J y) h
  have eq := congrFun e 0
  change H.cylinder J (x,0) = H.cylinder J (y,0) at eq
  rw [H.cylinderBase,H.cylinderBase] at eq
  have b : (E.restrict cut.left).e ∘ L.incoming.map = E.e ∘ C.incoming.map :=
    congrArg (E.e ∘ ·) cut.base
  have inj := D.incoming
  rw [b] at inj
  exact Prod.ext (inj.injective eq) rfl

theorem lineBase {u : I → W.X} (hu : H.IsLine J u) :
    ∃ x, u 0 = E.e (C.incoming.map x) := by
  rcases hu with ⟨z,_,rfl⟩|⟨z,hz,rfl⟩|⟨y,rfl⟩
  · have h : D.T.cyl (z,0) ∈ (E.restrict cut.left).low := by
      rw [← D.low]; exact mem_range_self z
    obtain ⟨x,hx⟩ := h
    exact ⟨x,H.leftBase hx.symm⟩
  · have h : G.T.cyl (z,0) ∈ (E.restrict cut.right).low := by
      rw [← G.low]; exact mem_range_self z
    obtain ⟨y,hy⟩ := h
    have nq : y ∉ H.Q := by
      intro hq
      exact hz ⟨⟨y,hq⟩,congrArg Prod.fst (G.T.cylinder.injective
        ((H.top.lower ⟨y,hq⟩).trans hy))⟩
    have hp : y ∈ H.P := interior_subset
      ((show y ∈ interior H.P ∪ interior H.Q by rw [H.cover]; trivial).resolve_right
        (fun a => nq (interior_subset a)))
    let p : ↥H.P := ⟨y,hp⟩
    refine ⟨H.x p,(congrArg (Relocate.move _ H.second) hy.symm).trans ?_⟩
    rw [Function.comp_apply,Relocate.onBody]
    exact H.lowerOutside nq (H.pred p).2
  · exact ⟨_,H.commonBase J y⟩

theorem onLine {u : I → W.X} (hu : H.IsLine J u) {x}
    (h : u 0 = E.e (C.incoming.map x)) (t : I) : H.cylinder J (x,t) = u t :=
  congrFun (H.uniqueTime J (H.cylinderLine J x) hu ((H.cylinderBase J x).trans h.symm)).1 t

theorem inCylinder {u : I → W.X} (hu : H.IsLine J u) (t : I) : u t ∈ range (H.cylinder J) := by
  obtain ⟨x,h⟩ := H.lineBase J hu
  exact ⟨(x,t),H.onLine J hu h t⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem cylinderRegion : range (H.cylinder J) ∪ (⋃ i, range (H.disk i)) = range E.e := by
  rw [← H.partsCover J]
  apply Subset.antisymm
  · rintro _ (⟨⟨x,t⟩,rfl⟩|hd)
    · have hu := H.cylinderLine J x
      change (fun u => H.cylinder J (x,u)) t ∈ _
      rcases hu with ⟨z,hz,eq⟩|⟨z,hz,eq⟩|⟨y,eq⟩
      · exact .inl (.inl (Eq.mp (congrArg (· ∈ H.earlierBody) (congrFun eq t).symm) ((H.earlierIff z t).mpr hz)))
      · exact .inl (.inr (Eq.mp (congrArg (· ∈ H.laterBody) (congrFun eq t).symm) ((H.laterIff z t).mpr hz)))
      · exact .inr ⟨_,(congrFun eq t).symm⟩
    · obtain ⟨i,w,rfl⟩ := mem_iUnion.mp hd
      cases i using Fin.addCases with
      | left i => exact .inl (.inl (H.earlierDisk i w))
      | right i => exact .inl (.inr (H.laterDisk i w))
  rintro x ((l|rr)|⟨⟨y,t⟩,rfl⟩)
  · have h := l.1
    rw [← Relocate.region D H.first] at h
    rcases h with ⟨⟨z,t⟩,rfl⟩|hd
    · exact .inl (H.inCylinder J (.inl ⟨z,(H.earlierIff z t).mp l,rfl⟩) t)
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp hd
    exact .inr (mem_iUnion.mpr ⟨i.castAdd s,w,by rw [disk,Fin.append_left]⟩)
  · have h := rr.1
    rw [← Relocate.region G H.second] at h
    rcases h with ⟨⟨z,t⟩,rfl⟩|hd
    · exact .inl (H.inCylinder J (.inr (.inl ⟨z,(H.laterIff z t).mp rr,rfl⟩)) t)
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp hd
    exact .inr (mem_iUnion.mpr ⟨i.natAdd r,w,by rw [disk,Fin.append_right,H.rightUnchanged]⟩)
  · obtain ⟨u,rfl⟩ := (H.clock y.val).interval.surjective t
    exact .inl (H.inCylinder J (.inr (.inr ⟨y,rfl⟩)) u)

variable {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem wallEquation (i w) :
    H.cylinder J ((F.lower i).a w,1) = H.disk i (wall w) := by
  cases i using Fin.addCases with
  | left i =>
    have h : D.T.foot i w ∉ range H.bottom.coord := by
      rintro ⟨p,eq⟩
      exact H.bottom.noFoot p (mem_iUnion.mpr ⟨i,w,eq.symm⟩)
    rw [disk,Fin.append_left]
    exact (H.onLine J (.inl ⟨_,h,rfl⟩) ((H.bases F).1 i w) 1).trans
      (((Relocate.trace D H.first).glue i _ _).mpr ⟨w,rfl,rfl⟩)
  | right i =>
    have h : G.T.foot i w ∉ range H.top.coord := by
      rintro ⟨p,eq⟩
      exact H.top.noFoot p (mem_iUnion.mpr ⟨i,w,eq.symm⟩)
    rw [disk,Fin.append_right,← H.rightUnchanged]
    exact (H.onLine J (.inr (.inl ⟨_,h,rfl⟩)) ((H.bases F).2 i w) 1).trans
      (((Relocate.trace G H.second).glue i _ _).mpr ⟨w,rfl,rfl⟩)

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem diskContact {i z} (h : H.disk i z ∈ range (H.cylinder J)) :
    z ∈ range wall := by
  obtain ⟨⟨x,t⟩,e⟩ := h
  have hu := H.cylinderLine J x
  have dis := (H.partsDisjoint J).1
  rcases hu with ⟨a,ha,eq⟩|⟨b,hb,eq⟩|⟨y,eq⟩
  · have he : (Relocate.trace D H.first).cyl (a,t) = H.disk i z := (congrFun eq t).symm.trans e
    cases i using Fin.addCases with
    | left i =>
      rw [disk,Fin.append_left] at he
      obtain ⟨w,_,hw⟩ := ((Relocate.trace D H.first).glue i _ z).mp he
      exact ⟨w,hw⟩
    | right i =>
      exact (disjoint_left.mp dis ((H.earlierIff a t).mpr ha) (he.symm ▸ H.laterDisk i z)).elim
  · have he : (Relocate.trace G H.second).cyl (b,t) = H.disk i z := (congrFun eq t).symm.trans e
    cases i using Fin.addCases with
    | left i =>
      exact (disjoint_left.mp dis.symm ((H.laterIff b t).mpr hb) (he.symm ▸ H.earlierDisk i z)).elim
    | right i =>
      rw [disk,Fin.append_right,← H.rightUnchanged] at he
      obtain ⟨w,_,hw⟩ := ((Relocate.trace G H.second).glue i _ z).mp he
      exact ⟨w,hw⟩
  · exact (disjoint_left.mp (H.clearBand J i) ⟨_,(congrFun eq t).symm.trans e⟩
      (mem_range_self z)).elim

theorem cylinderGlue (i p z) : H.cylinder J p = H.disk i z ↔
    ∃ w, p = ((F.lower i).a w,1) ∧ wall w = z := by
  constructor
  · intro eq
    obtain ⟨w,rfl⟩ := H.diskContact J (i := i) (z := z) ⟨p,eq⟩
    exact ⟨w,H.cylinderInjective J (eq.trans (H.wallEquation J F i w).symm),rfl⟩
  · rintro ⟨w,rfl,rfl⟩
    exact H.wallEquation J F i w

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem commonTop (y : H.common) : H.column J y 1 =
    E.e (C.outgoing.map (H.z ⟨y.val,y.property.2⟩)) := by
  let q : ↥H.Q := ⟨y.val,y.property.2⟩
  refine (congrArg J.map (show H.changeTime (y,1) = (y,after H.ratioPos 1) from
    Prod.ext rfl (Subtype.ext (H.clock y.val).finish))).trans ((J.right y 1).trans ?_)
  exact (congrFun H.upEq (q,1)).trans
    ((H.top.upper q).trans (congrArg E.e (congrFun cut.top _)))

theorem cylinderLines (x y z) (xy : f x y) (yz : g y z) :
    H.cylinder J (x,1) = E.e (C.outgoing.map z) := by
  obtain ⟨rev⟩ := h.reverse
  by_cases hp : y ∈ H.P
  · by_cases hq : y ∈ H.Q
    · let a : H.common := ⟨y,hp,hq⟩
      have low : H.column J a 0 = E.e (C.incoming.map x) :=
        (H.commonBase J a).trans (congrArg (E.e ∘ C.incoming.map)
          (l.unique (H.pred ⟨y,hp⟩).2 xy))
      exact (H.onLine J (.inr (.inr ⟨a,rfl⟩)) low 1).trans
        ((H.commonTop J a).trans (congrArg (E.e ∘ C.outgoing.map)
          (rev.unique (H.succ ⟨y,hq⟩).2 yz)))
    obtain ⟨v,_,lo,hi⟩ := (G.marked.2.2.2.2.2.2.1 _ _).mp yz
    have out : v ∉ range H.top.coord := by
      rintro ⟨q,rfl⟩
      have e : q.val = y := G.incoming.injective ((H.top.lower q).symm.trans lo.symm)
      exact hq (e ▸ q.property)
    have b : (Relocate.trace G H.second).cyl (v,0) = E.e (C.incoming.map x) := by
      refine (congrArg (Relocate.move _ H.second) lo.symm).trans ?_
      rw [Function.comp_apply,Relocate.onBody]
      exact H.lowerOutside hq xy
    refine (H.onLine J (.inr (.inl ⟨v,out,rfl⟩)) b 1).trans ?_
    refine (congrArg (Relocate.move _ H.second) hi.symm).trans ?_
    rw [Function.comp_apply,Relocate.onBody]
    exact (H.rightFix _ (.inl (mem_range_self z))).trans (congrArg E.e (congrFun cut.top z))
  have hq : y ∈ H.Q := interior_subset
    ((show y ∈ interior H.P ∪ interior H.Q by rw [H.cover]; trivial).resolve_left
      (fun a => hp (interior_subset a)))
  let q : ↥H.Q := ⟨y,hq⟩
  obtain ⟨v,_,lo,hi⟩ := (D.marked.2.2.2.2.2.2.1 _ _).mp xy
  have out : v ∉ range H.bottom.coord := by
    rintro ⟨p,rfl⟩
    have e := D.incoming.injective ((H.bottom.lower p).symm.trans lo.symm)
    obtain ⟨r⟩ := l.reverse
    have ey : p.val = y := r.unique (H.pred p).2 (e.symm ▸ xy)
    exact hp (ey ▸ p.property)
  refine (H.onLine J (.inl ⟨v,out,rfl⟩) (H.leftBase lo.symm) 1).trans ?_
  refine (congrArg (Relocate.move _ H.first) hi.symm).trans ?_
  rw [Function.comp_apply,Relocate.onBody]
  have hv : H.v.val y = 0 := Classical.byContradiction fun ne =>
    hp (interior_subset (H.v.small (subset_closure ne)))
  have hw : 1 ≤ H.w.val y := by rw [H.leftWt]; linarith [H.rightWt y]
  have eq := H.left.shift.full q hw
  change H.left.shift.map (H.fit.lower.map (y,0)) = _ at eq
  rw [H.fit.lower.zero] at eq
  have ez := rev.unique (H.succ q).2 yz
  exact eq.trans ((congrFun H.upEq (q,1)).trans ((H.top.upper q).trans
    ((congrArg ((E.restrict cut.right).e ∘ R.outgoing.map) ez).trans
      (congrArg E.e (congrFun cut.top z)))))
end Absorption.Pair
namespace Child
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)

theorem incomingCoordinates : ∃ e : A.X ≃ₜ D.T.N.X,
    (∀ x, D.T.cyl (e x,0) = E.e (L.incoming.map x)) ∧
    ∀ x, matchesAt (charts A.smooth) (charts D.T.N.smooth) e x := by
  have ex (x) : ∃ z, D.T.cyl (z,0) = E.e (L.incoming.map x) := by
    change E.e (L.incoming.map x) ∈ D.T.low
    rw [D.low]; exact mem_range_self x
  choose e he using ex
  have emb : IsEmbedding e := by
    apply (D.T.cylinder.comp (isEmbedding_prodMkLeft (0:I))).of_comp_iff.mp
    rw [show (D.T.cyl ∘ (fun x => (x,(0:I)))) ∘ e = E.e ∘ L.incoming.map from funext he]
    exact D.incoming
  have sur : Function.Surjective e := by
    intro z
    have mem : D.T.cyl (z,0) ∈ E.low := by rw [← D.low]; exact mem_range_self z
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,congrArg Prod.fst (D.T.cylinder.injective ((he x).trans hx))⟩
  refine ⟨emb.toHomeomorphOfSurjective sur,he,?_⟩
  intro x n s u t eq
  have a := D.marked.2.2.2.2.1 x n s u t eq
  rw [show E.e ∘ L.incoming.map = (fun z => D.T.cyl (z,0)) ∘ e from (funext he).symm] at a
  exact a.trans (D.T.bottom _ n s (e ∘ u) t rfl).symm

end Child
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

def raw (emb : IsEmbedding (H.cylinder J))
    (prod : ∀ p : A.X × I, p.1 ∉ ⋃ i, range (F.lower i).a →
      matchesAt (pair (charts A.smooth) (ambient Subtype.val))
        (tests (patches W.smooth.smoothStructure.val)) (H.cylinder J) p) :
    Trace (patches W.smooth.smoothStructure.val) ∅ k q (r+s) where
  N := A.toBody
  compact := A.closed.1
  cyl := H.cylinder J
  cylinder := emb
  foot := fun i => (F.lower i).a
  framed := fun i => ⟨(F.lower i).emb,(F.lower i).smooth⟩
  apart := F.lowerApart
  interiorFeet := fun i => by rw [show boundary A.smooth = ∅ from A.closed.2]; exact disjoint_empty _
  disk := H.disk
  disks := H.disks
  separate := H.separate
  glue := H.cylinderGlue J F
  fixed := fun p => by rw [show boundary A.smooth = ∅ from A.closed.2]; exact Iff.rfl
  away := fun _ => disjoint_empty _
  product := prod
  bottom := by
    have eq : (fun x => H.cylinder J (x,0)) = (E.restrict cut.left).e ∘ L.incoming.map :=
      (funext (H.cylinderBase J)).trans (congrArg (fun a => E.e ∘ a) cut.base.symm)
    rw [eq]
    exact D.marked.2.2.2.2.1

theorem rawLevel (emb prod) :
    Trace.smoothLevel (A := patches W.smooth.smoothStructure.val) (S := ∅)
      (H.raw J F emb prod).high := by
  have hi := highOfLines F (H.raw J F emb prod) (Equiv.refl A.X)
    (fun _ _ => rfl) (H.free F) (by
      rintro x z ⟨y,h,g⟩; exact H.cylinderLines J x y z h g)
  rw [hi]
  have out : E.e ∘ C.outgoing.map = (E.restrict cut.right).e ∘ R.outgoing.map :=
    congrArg (fun a => E.e ∘ a) cut.top.symm
  exact ⟨B.toBody,_,B.closed.1,G.outgoing,congrArg Set.range out.symm,
    G.marked.2.2.2.2.2.1,B.closed.2.symm⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem realizesEarlier (z : D.T.N.X)
    (ok : ∀ p, H.bottom.coord p = z → 2/3 ≤ (H.η p.val).val) :
    H.IsLine J (fun t => (Relocate.trace D H.first).cyl (z,t)) := by
  by_cases h : z ∈ range H.bottom.coord
  · obtain ⟨p,rfl⟩ := h
    have hw : H.w.val p.val ≠ 0 := by rw [H.leftWt]; linarith [ok p rfl]
    let y : H.common := ⟨p.val,p.property,interior_subset (H.w.small (subset_closure hw))⟩
    refine .inr (.inr ⟨y,funext fun t => ?_⟩)
    exact ((H.agreeLeft J y (ok p rfl) t).trans ((H.relocatedLeft y (unitInterval.symm t)).trans
      (by rw [unitInterval.symm_symm]))).symm
  exact .inl ⟨z,h,rfl⟩

theorem realizesLater (z : G.T.N.X)
    (ok : ∀ q, H.top.coord q = z → (H.η q.val).val ≤ 1/3) :
    H.IsLine J (fun t => (Relocate.trace G H.second).cyl (z,t)) := by
  by_cases h : z ∈ range H.top.coord
  · obtain ⟨q,rfl⟩ := h
    have hv : H.v.val q.val ≠ 0 := by rw [H.rightWt]; linarith [ok q rfl]
    let y : H.common := ⟨q.val,interior_subset (H.v.small (subset_closure hv)),q.property⟩
    exact .inr (.inr ⟨y,funext fun t =>
      ((H.agreeRight J y (ok q rfl) t).trans (H.relocatedRight y t)).symm⟩)
  exact .inr (.inl ⟨z,h,rfl⟩)

theorem continuousEta : Continuous (fun z => (H.η z).val) := continuous_iff_continuousAt.mpr
  fun z => (continuous_apply (0 : Fin 1)).continuousAt.comp (H.smooth z).1

def firstOpen := (H.x '' {p | (H.η p.val).val ≤ 2/3})ᶜ
def secondOpen := {y : M.X | (H.η y).val < 1/3}

theorem openFirst : IsOpen H.firstOpen := by
  let := A.smooth.topologicalManifold.hausdorff
  letI := isCompact_iff_compactSpace.mp H.cp
  have cx := (Labels.graphContinuous l H.x Subtype.val (fun p => (H.pred p).2)).mpr
    continuous_subtype_val
  exact ((isClosed_le (H.continuousEta.comp continuous_subtype_val)
    continuous_const).isCompact.image cx).isClosed.isOpen_compl

theorem openSecond : IsOpen H.secondOpen := isOpen_lt H.continuousEta continuous_const

theorem secondSub : H.secondOpen ⊆ H.P := by
  intro y hy
  have h : H.v.val y ≠ 0 := by
    change (H.η y).val < 1/3 at hy
    rw [H.rightWt]; linarith
  exact interior_subset (H.v.small (subset_closure h))

theorem firstModel (x : A.X) (hx : x ∈ H.firstOpen) (z)
    (hz : D.T.cyl (z,0) = (E.restrict cut.left).e (L.incoming.map x)) (t : I) :
    H.cylinder J (x,t) = (Relocate.trace D H.first).cyl (z,t) := by
  refine H.onLine J (H.realizesEarlier J z ?_) (H.leftBase hz) t
  rintro p rfl
  exact le_of_not_ge (fun a => hx ⟨p,a,D.incoming.injective ((H.bottom.lower p).symm.trans hz)⟩)

theorem secondModel (x : A.X) (y : M.X) (hy : y ∈ H.secondOpen) (xy : f x y) (z)
    (hz : G.T.cyl (z,0) = (E.restrict cut.right).e (R.incoming.map y)) (t : I) :
    H.cylinder J (x,t) = (Relocate.trace G H.second).cyl (z,t) := by
  have ok (q) (e : H.top.coord q = z) : (H.η q.val).val ≤ 1/3 := by
    subst z
    have a : q.val = y := G.incoming.injective ((H.top.lower q).symm.trans hz)
    rw [a]; exact le_of_lt hy
  have line := H.realizesLater J z ok
  refine H.onLine J line ?_ t
  by_cases hq : y ∈ H.Q
  · let a : H.common := ⟨y,H.secondSub hy,hq⟩
    have eq : H.top.coord ⟨y,hq⟩ = z := congrArg Prod.fst (G.T.cylinder.injective
      ((H.top.lower ⟨y,hq⟩).trans hz.symm))
    subst z
    exact (H.relocatedRight a 0).symm.trans ((H.agreeRight J a (le_of_lt hy) 0).symm.trans
      ((H.commonBase J a).trans (congrArg (E.e ∘ C.incoming.map)
        (l.unique (H.pred ⟨y,H.secondSub hy⟩).2 xy))))
  refine (congrArg (Relocate.move _ H.second) hz).trans ?_
  rw [Relocate.onBody]
  exact H.lowerOutside hq xy
end Absorption.Pair
namespace Child
variable {l : Batch k q L r f} {E : Place (patches W.smooth.smoothStructure.val) L}
  {U : Set A.X} (D : Child W l E U)

theorem regularBase (x : A.X) (hx : ∃ y, f x y) (z)
    (hz : D.T.cyl (z,0) = E.e (L.incoming.map x)) :
    z ∉ ⋃ i, range (D.T.foot i) := by
  obtain ⟨y,xy⟩ := hx
  obtain ⟨a,h,lo,_⟩ := (D.marked.2.2.2.2.2.2.1 x y).mp xy
  have eq : z = a := congrArg Prod.fst (D.T.cylinder.injective (hz.trans lo))
  exact eq.symm ▸ h
end Child

theorem predecessorOpen {l : Batch k q L r f}
    {V : Set M.X} (o : IsOpen V) {b : ↥V → A.X} (hb : ∀ y, f (b y) y.val) :
    IsOpenEmbedding b := by
  let := A.smooth.topologicalManifold.hausdorff
  obtain ⟨F⟩ := Labels.outerFaces l id
  obtain ⟨e,he,_⟩ := F.transport
  have op : IsOpen F.oldOutside := by
    unfold Labels.OuterFaces.oldOutside
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (F.lower i).emb.continuous).isClosed).isOpen_compl
  let v : ↥V → ↥F.newOutside := fun y => ⟨y.val,(F.image _).mp ⟨_,hb y⟩⟩
  have ev : IsEmbedding v := IsEmbedding.subtypeVal.of_comp_iff.mp
    (show IsEmbedding (Subtype.val : V → M.X) from .subtypeVal)
  have ov : IsOpenEmbedding v := by
    refine ⟨ev,?_⟩
    rw [show range v = Subtype.val ⁻¹' V by
      ext x
      constructor
      · rintro ⟨y,rfl⟩; exact y.property
      · intro h; exact ⟨⟨x.val,h⟩,Subtype.ext rfl⟩]
    exact o.preimage continuous_subtype_val
  have eq : b = Subtype.val ∘ e.symm ∘ v := by
    funext y
    have h := he (e.symm (v y))
    rw [e.apply_symm_apply] at h
    exact l.unique (hb y) h
  rw [eq]
  exact op.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp ov)
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

def LocalFamily (x : A.X) : Prop :=
  ∃ (Z : Closed.{0} d) (V : Set Z.X) (b : ↥V → A.X),
    IsOpenEmbedding b ∧ x ∈ range b ∧
    (∀ z, matchesAt (levelPlots Z V) (charts A.smooth) b z) ∧
    Continuous (H.cylinder J ∘ Prod.map b (id : I → I)) ∧
    ∀ p : ↥V × I, (∃ w y, f (b p.1) y ∧ g y w) →
      matchesAt (pair (levelPlots Z V) (ambient Subtype.val))
        (tests (patches W.smooth.smoothStructure.val))
        (H.cylinder J ∘ Prod.map b id) p

theorem familyFirst (x) (hx : x ∈ H.firstOpen) : H.LocalFamily J x := by
  obtain ⟨e,he,pe⟩ := D.incomingCoordinates
  let v := (Subtype.val : ↥H.firstOpen → A.X)
  let j := Prod.map (e ∘ v) (id : I → I)
  have eq : H.cylinder J ∘ Prod.map v (id : I → I) = (Relocate.trace D H.first).cyl ∘ j :=
    funext fun p => H.firstModel J _ p.1.property _ (he _) _
  refine ⟨A,H.firstOpen,v,H.openFirst.isOpenEmbedding_subtypeVal,⟨⟨x,hx⟩,rfl⟩,
    fun _ _ _ _ _ _ => Iff.rfl,?_,?_⟩
  · rw [eq]
    exact (Relocate.trace D H.first).cylinder.continuous.comp
      ((e.continuous.comp continuous_subtype_val).prodMap continuous_id)
  · rw [eq]
    rintro p ⟨w,y,xy,_⟩ n s u t h
    have outside := D.regularBase _ ⟨y,xy⟩ _ (he _)
    exact (and_congr_left' (pe _ n s (v ∘ Prod.fst ∘ u) t rfl)).trans
      ((Relocate.trace D H.first).product (j p) outside n s (j ∘ u) t (congrArg j h))

theorem familySecond (x y) (xy : f x y) (hy : y ∈ H.secondOpen) : H.LocalFamily J x := by
  let v := (Subtype.val : ↥H.secondOpen → M.X)
  let b : ↥H.secondOpen → A.X := fun z => H.x ⟨z.val,H.secondSub z.property⟩
  have rel (z) : f (b z) (v z) := (H.pred _).2
  obtain ⟨e,he,pe⟩ := G.incomingCoordinates
  let j := Prod.map (e ∘ v) (id : I → I)
  have eq : H.cylinder J ∘ Prod.map b (id : I → I) = (Relocate.trace G H.second).cyl ∘ j :=
    funext fun p => H.secondModel J _ _ p.1.property (rel p.1) _ (he _) _
  refine ⟨M,H.secondOpen,b,predecessorOpen (l := l) H.openSecond rel,
    ⟨⟨y,hy⟩,l.unique (rel _) xy⟩,?_,?_,?_⟩
  · intro p n s u t _
    exact (Labels.graphPlots l (b ∘ u) (v ∘ u) (fun a => rel _) t).symm
  · rw [eq]
    exact (Relocate.trace G H.second).cylinder.continuous.comp
      ((e.continuous.comp continuous_subtype_val).prodMap continuous_id)
  · rw [eq]
    rintro p ⟨w,z,bz,zw⟩ n s u t h
    obtain ⟨rev⟩ := l.reverse
    have az : v p.1 = z := rev.unique (rel _) bz
    subst z
    have outside := G.regularBase _ ⟨w,zw⟩ _ (he _)
    exact (and_congr_left' (pe _ n s (v ∘ Prod.fst ∘ u) t rfl)).trans
      ((Relocate.trace G H.second).product (j p) outside n s (j ∘ u) t (congrArg j h))

theorem familyCommon (x y) (xy : f x y) (hy : y ∈ interior H.P ∩ interior H.Q) :
    H.LocalFamily J x := by
  let V := interior H.P ∩ interior H.Q
  let v : ↥V → H.common := Set.inclusion (inter_subset_inter interior_subset interior_subset)
  let b : ↥V → A.X := fun z => H.x ⟨z.val,interior_subset z.property.1⟩
  have rel (z) : f (b z) z.val := (H.pred _).2
  let j := Prod.map v (id : I → I)
  have eq : H.cylinder J ∘ Prod.map b (id : I → I) = J.map ∘ H.changeTime ∘ j :=
    funext fun p => H.onLine J (.inr (.inr ⟨v p.1,rfl⟩)) (H.commonBase J (v p.1)) _
  refine ⟨M,V,b,predecessorOpen (l := l) (isOpen_interior.inter isOpen_interior) rel,
    ⟨⟨y,hy⟩,l.unique (rel _) xy⟩,?_,?_,?_⟩
  · intro p n s u t _
    exact (Labels.graphPlots l (b ∘ u) (Subtype.val ∘ u) (fun a => rel _) t).symm
  · rw [eq]
    exact J.emb.continuous.comp (H.changeEmb.continuous.comp
      ((IsEmbedding.inclusion _).continuous.prodMap continuous_id))
  · rw [eq,body_tests W]
    intro p _ n s u t _
    exact (H.changePlots _ n s (j ∘ u) t rfl).trans
      (H.bandRegular J _ n s (H.changeTime ∘ j ∘ u) t rfl)

theorem families (x : A.X) : H.LocalFamily J x := by
  by_cases hx : x ∈ H.firstOpen
  · exact H.familyFirst J x hx
  obtain ⟨p,le,rfl⟩ := notMem_compl_iff.mp hx
  change (H.η p.val).val ≤ 2/3 at le
  rcases lt_or_ge (H.η p.val).val (1/3) with lt|ge
  · exact H.familySecond J _ _ (H.pred p).2 lt
  exact H.familyCommon J _ _ (H.pred p).2 (H.overlap p.val ge le).1

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)

theorem cylinderEmb : IsEmbedding (H.cylinder J) := by
  let := A.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  suffices c : Continuous (H.cylinder J) from
    (c.isClosedEmbedding (H.cylinderInjective J)).isEmbedding
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,t⟩
  obtain ⟨Z,V,b,eb,⟨y,rfl⟩,_,c,_⟩ := H.families J x
  exact (eb.prodMap (IsOpenEmbedding.id (X := I))).continuousAt_iff.mp (c.continuousAt
    (x := (y,t)))

open Filter
theorem cylinderPlots (x : A.X) (t : I) (reg : ∃ w y, f x y ∧ g y w) :
    matchesAt (pair (charts A.smooth) (ambient Subtype.val))
      (tests (patches W.smooth.smoothStructure.val)) (H.cylinder J) (x,t) := by
  rw [body_tests W]
  obtain ⟨Z,V,b,eb,⟨z,rfl⟩,pb,_,m⟩ := H.families J x
  rw [body_tests W] at m
  intro n s u a ha
  by_cases cf : ContinuousAt (Prod.fst ∘ u) a
  · letI : Nonempty ↥V := ⟨z⟩
    let v := Function.invFun b ∘ Prod.fst ∘ u
    have e : b ∘ v =ᶠ[𝓝 a] Prod.fst ∘ u := by
      have near : ∀ᶠ y in 𝓝 ((Prod.fst ∘ u) a), y ∈ range b := by
        rw [Function.comp_apply,ha]
        exact eb.isOpen_range.mem_nhds (mem_range_self _)
      exact (cf.eventually near).mono fun y hy => Function.invFun_eq hy
    have eq : v a = z := eb.injective (e.eq_of_nhds.trans (congrArg Prod.fst ha))
    let j := fun y => (v y,(u y).2)
    have ej : Prod.map b (id : I → I) ∘ j =ᶠ[𝓝 a] u := e.mono fun y hy => Prod.ext hy rfl
    have a₁ := pb z n s v a eq
    have a₂ := m (z,t) reg n s j a (Prod.ext eq (show (u a).2 = t from congrArg Prod.snd ha))
    refine Iff.trans (and_congr_left' (Iff.trans ?_ a₁.symm)) (a₂.trans ?_)
    · exact ⟨fun h => CollarComparison.charts_congr h e.symm,
        fun h => CollarComparison.charts_congr h e⟩
    · exact ⟨fun h => CollarComparison.charts_congr h (ej.fun_comp (H.cylinder J)),
        fun h => CollarComparison.charts_congr h (ej.fun_comp (H.cylinder J)).symm⟩
  exact iff_of_false (fun h => cf h.1.1) (fun h => cf (continuousAt_fst.comp
    ((H.cylinderEmb J).isInducing.continuousAt_iff.mpr h.1)))

variable {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

def joinedTrace := H.raw J F (H.cylinderEmb J)
  (fun p h => H.cylinderPlots J p.1 p.2 ((F.domain p.1).mpr h))

end Absorption.Pair
namespace BaseChange
variable {m n : ℕ}
  (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q m)
  (S : Trace (patches W.smooth.smoothStructure.val) ∅ k q n)

def tube (U : Set S.N.X) : Set T.N.X :=
  {x | ∃ z ∈ U, S.cyl (z,0) = T.cyl (x,0)}

theorem closed {U : Set S.N.X} (h : IsClosed U) : IsClosed (tube T S U) := by
  let := S.compact
  let := W.smooth.topologicalManifold.hausdorff
  have c := S.cylinder.continuous.comp (isEmbedding_prodMkLeft (0:I)).continuous
  exact (h.isCompact.image c).isClosed.preimage
    (T.cylinder.continuous.comp (isEmbedding_prodMkLeft (0:I)).continuous)

theorem close (U : Set S.N.X) : closure (tube T S U) ⊆ tube T S (closure U) :=
  closure_minimal (fun _ ⟨z,h,e⟩ => ⟨z,subset_closure h,e⟩) (closed T S isClosed_closure)

theorem apart {U V : Set S.N.X} (h : Disjoint (closure U) (closure V)) :
    Disjoint (closure (tube T S U)) (closure (tube T S V)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨z,hz,e⟩ := close T S U hx
  obtain ⟨w,hw,f⟩ := close T S V hy
  have eq : z = w := congrArg Prod.fst (S.cylinder.injective (e.trans f.symm))
  exact disjoint_left.mp h hz (eq.symm ▸ hw)

theorem room {U : Set S.N.X} {i : Fin m} {j : Fin n} (h : S.disk j = T.disk i)
    (sub : range (S.foot j) ⊆ U)
    (full : ∀ z ∈ U, ∃ x, ∀ t, S.cyl (z,t) = T.cyl (x,t)) :
    range (T.foot i) ⊆ tube T S U := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,e⟩ := full _ (sub (mem_range_self w))
  have eq : (x,(1:I)) = (T.foot i w,1) := by
    apply T.cylinder.injective
    exact (e 1).symm.trans (((S.glue j _ _).mpr ⟨w,rfl,rfl⟩).trans
      ((congrFun h _).trans ((T.glue i _ _).mpr ⟨w,rfl,rfl⟩).symm))
  exact ⟨_,sub (mem_range_self w),(e 0).trans (congrArg (fun a => T.cyl (a,0))
    (congrArg Prod.fst eq))⟩

theorem block (K : AttachmentCharts S) (i : Fin m) (j : Fin n)
    (disk : S.disk j = T.disk i)
    (full : ∀ z ∈ K.tube j, ∃ x, ∀ t, S.cyl (z,t) = T.cyl (x,t)) :
    Nonempty (LocalBlock T i (tube T S (K.tube j))) := by
  let U := K.tube j
  let V := tube T S U
  choose b hb using fun z : ↥U => full z.val z.property
  let v : ↥U → ↥V := fun z => ⟨b z,z.val,z.property,hb z 0⟩
  let a := fun x : ↥V => T.cyl (x.val,0)
  let c := fun z : ↥U => S.cyl (z.val,0)
  have eq : a ∘ v = c := funext fun z => (hb z 0).symm
  have ea : IsEmbedding a := (T.cylinder.comp (isEmbedding_prodMkLeft _)).comp .subtypeVal
  have ec : IsEmbedding c := (S.cylinder.comp (isEmbedding_prodMkLeft _)).comp .subtypeVal
  have ev := ea.of_comp_iff.mp (show IsEmbedding (a ∘ v) by rw [eq]; exact ec)
  have sur : Function.Surjective v := by
    rintro ⟨x,z,hz,e⟩
    exact ⟨⟨z,hz⟩,ea.injective ((hb ⟨z,hz⟩ 0).symm.trans e)⟩
  refine ⟨⟨n,S,K,j,disk,ev.toHomeomorphOfSurjective sur,?_,?_,fun x t => (hb x t).symm⟩⟩
  · intro x r s f t h
    have p := S.bottom _ r s (Subtype.val ∘ f) t rfl
    have q := T.bottom _ r s (Subtype.val ∘ v ∘ f) t rfl
    change _ ↔ tests _ s ((a ∘ v) ∘ f) t at q
    rw [eq] at q
    exact p.trans q.symm
  · intro w
    let z : ↥U := ⟨_,(K.room j).2 (mem_range_self w)⟩
    apply congrArg Prod.fst (show (b z,(1:I)) = (T.foot i w,1) from ?_)
    apply T.cylinder.injective
    exact (hb z 1).symm.trans (((S.glue j _ _).mpr ⟨w,rfl,rfl⟩).trans
      ((congrFun disk _).trans ((T.glue i _ _).mpr ⟨w,rfl,rfl⟩).symm))
end BaseChange
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

def firstTube (i : Fin r) : Set A.X := BaseChange.tube (H.joinedTrace J F) (Relocate.trace D H.first) (D.H.tube i)
def secondTube (i : Fin s) : Set A.X := BaseChange.tube (H.joinedTrace J F) (Relocate.trace G H.second) (G.H.tube i)

theorem fullEarlier (i z) (h : z ∈ D.H.tube i) :
    ∃ x, ∀ t, (Relocate.trace D H.first).cyl (z,t) = H.cylinder J (x,t) := by
  have no : z ∉ range H.bottom.coord := by
    rintro ⟨p,rfl⟩
    exact H.bottom.outside p i (subset_closure h)
  have line : H.IsLine J (fun t => (Relocate.trace D H.first).cyl (z,t)) := .inl ⟨z,no,rfl⟩
  obtain ⟨x,hx⟩ := H.lineBase J line
  exact ⟨x,fun t => (H.onLine J line hx t).symm⟩

theorem fullLater (i z) (h : z ∈ G.H.tube i) :
    ∃ x, ∀ t, (Relocate.trace G H.second).cyl (z,t) = H.cylinder J (x,t) := by
  have no : z ∉ range H.top.coord := by
    rintro ⟨q,rfl⟩
    exact H.top.outside q i (subset_closure h)
  have line : H.IsLine J (fun t => (Relocate.trace G H.second).cyl (z,t)) := .inr (.inl ⟨z,no,rfl⟩)
  obtain ⟨x,hx⟩ := H.lineBase J line
  exact ⟨x,fun t => (H.onLine J line hx t).symm⟩

theorem firstOpenTube (i) : IsOpen (H.firstTube J F i) := by
  obtain ⟨e,he,_⟩ := D.incomingCoordinates
  have eq : H.firstTube J F i = e ⁻¹' D.H.tube i := by
    ext x
    have h := (H.leftBase (he x)).trans (H.cylinderBase J x).symm
    constructor
    · rintro ⟨z,hz,eq⟩
      have ez : z = e x := congrArg Prod.fst
        ((Relocate.trace D H.first).cylinder.injective (eq.trans h.symm))
      exact (show e x ∈ D.H.tube i from ez ▸ hz)
    exact fun hx => ⟨_,hx,h⟩
  rw [eq]
  exact (D.H.room i).1.preimage e.continuous

theorem secondOpenTube (i) : IsOpen (H.secondTube J F i) := by
  obtain ⟨e,he,_⟩ := G.incomingCoordinates
  let Z := e ⁻¹' G.H.tube i
  have o : IsOpen Z := (G.H.room i).1.preimage e.continuous
  have nq (z : ↥Z) : z.val ∉ H.Q := by
    intro hq
    let q : ↥H.Q := ⟨z.val,hq⟩
    have eq : H.top.coord q = e z.val := congrArg Prod.fst
      (G.T.cylinder.injective ((H.top.lower q).trans (he _).symm))
    exact H.top.outside q i (subset_closure (eq.symm ▸ (show e z.val ∈ G.H.tube i from z.property)))
  have hp (z : ↥Z) : z.val ∈ H.P := interior_subset
    ((show z.val ∈ interior H.P ∪ interior H.Q by rw [H.cover]; trivial).resolve_right
      (fun a => nq z (interior_subset a)))
  let b : ↥Z → A.X := fun z => H.x ⟨z.val,hp z⟩
  have rel (z) : f (b z) z.val := (H.pred _).2
  have eq (z : ↥Z) : (Relocate.trace G H.second).cyl (e z.val,0) = H.cylinder J (b z,0) := by
    refine (congrArg (Relocate.move _ H.second) (he z.val)).trans ?_
    rw [Relocate.onBody,H.cylinderBase]
    exact H.lowerOutside (nq z) (rel z)
  have im : H.secondTube J F i = range b := by
    ext x
    constructor
    · rintro ⟨u,hu,hx⟩
      obtain ⟨z,rfl⟩ := e.surjective u
      exact ⟨⟨z,hu⟩,congrArg Prod.fst (H.cylinderInjective J ((eq ⟨z,hu⟩).symm.trans hx))⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,z.property,eq z⟩
  rw [im]
  exact (predecessorOpen (l := l) o rel).isOpen_range
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

def tubes : Fin (r+s) → Set A.X := Fin.append (H.firstTube J F) (H.secondTube J F)

theorem tubeRoom (i) : IsOpen (H.tubes J F i) ∧ range (F.lower i).a ⊆ H.tubes J F i := by
  cases i using Fin.addCases with
  | left i =>
    rw [tubes,Fin.append_left]
    refine ⟨H.firstOpenTube J F i,BaseChange.room (H.joinedTrace J F)
      (Relocate.trace D H.first) (i := i.castAdd s) (j := i) ?_ (D.H.room i).2 (H.fullEarlier J i)⟩
    change _ = H.disk _
    rw [disk,Fin.append_left]
  | right i =>
    rw [tubes,Fin.append_right]
    refine ⟨H.secondOpenTube J F i,BaseChange.room (H.joinedTrace J F)
      (Relocate.trace G H.second) (i := i.natAdd r) (j := i) ?_ (G.H.room i).2 (H.fullLater J i)⟩
    change _ = H.disk _
    rw [disk,Fin.append_right,H.rightUnchanged]

theorem localBlock (i) : Nonempty (LocalBlock (H.joinedTrace J F) i (H.tubes J F i)) := by
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨K,e⟩ := Relocate.transportCharts H.first D (Relocate.transportWall H.first D)
    rw [tubes,Fin.append_left,firstTube,← e]
    apply BaseChange.block _ _ K _ i
    · change _ = H.disk _
      rw [disk,Fin.append_left]
    · rw [e]; exact H.fullEarlier J i
  | right i =>
    obtain ⟨K,e⟩ := Relocate.transportCharts H.second G (Relocate.transportWall H.second G)
    rw [tubes,Fin.append_right,secondTube,← e]
    apply BaseChange.block _ _ K _ i
    · change _ = H.disk _
      rw [disk,Fin.append_right,H.rightUnchanged]
    · rw [e]; exact H.fullLater J i

theorem tubeCross (i j) :
    Disjoint (closure (H.firstTube J F i)) (closure (H.secondTube J F j)) := by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨z,hz,e⟩ := BaseChange.close (H.joinedTrace J F) (Relocate.trace D H.first)
    (D.H.tube i) hi
  obtain ⟨u,hu,b⟩ := BaseChange.close (H.joinedTrace J F) (Relocate.trace G H.second)
    (G.H.tube j) hj
  have l : z ∉ range H.bottom.coord := by
    rintro ⟨p,rfl⟩
    exact H.bottom.outside p i hz
  have r : u ∉ range H.top.coord := by
    rintro ⟨q,rfl⟩
    exact H.top.outside q j hu
  exact disjoint_left.mp (H.partsDisjoint J).1 ((H.earlierIff z 0).mpr l)
    ((e.trans b.symm).symm ▸ (H.laterIff u 0).mpr r)

theorem tubeApart : Pairwise fun i j => Disjoint (closure (H.tubes J F i))
    (closure (H.tubes J F j)) := by
  intro i j ne
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [tubes,Fin.append_left,Fin.append_right]
  · exact BaseChange.apart (H.joinedTrace J F) (Relocate.trace D H.first)
      (D.H.apart (fun e => ne (congrArg (Fin.castAdd s) e)))
  · exact H.tubeCross J F _ _
  · exact (H.tubeCross J F _ _).symm
  · exact BaseChange.apart (H.joinedTrace J F) (Relocate.trace G H.second)
      (G.H.apart (fun e => ne (congrArg (Fin.natAdd r) e)))

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem supported {O : Set A.X} (cu : closure U ⊆ O)
    (pull : ∀ y ∈ closure V, ∃ x ∈ O, f x y)
    (sep : ∀ x ∈ closure U, ∀ y ∈ closure V, ¬ f x y)
    (i) : closure (H.tubes J F i) ⊆ O := by
  have inc : E.e ∘ C.incoming.map = (E.restrict cut.left).e ∘ L.incoming.map :=
    congrArg (fun a => E.e ∘ a) cut.base.symm
  have li : IsEmbedding (E.e ∘ C.incoming.map) := inc.symm ▸ D.incoming
  intro x hx
  cases i using Fin.addCases with
  | left i =>
    rw [tubes,Fin.append_left] at hx
    obtain ⟨z,hz,eq⟩ := BaseChange.close (H.joinedTrace J F) (Relocate.trace D H.first)
      (D.H.tube i) hx
    obtain ⟨a,ha,ea⟩ := H.earlierSupport i z hz
    have e : a = x := li.injective (ea.trans (eq.trans (H.cylinderBase J x)))
    exact e ▸ cu (subset_closure ha)
  | right i =>
    rw [tubes,Fin.append_right] at hx
    obtain ⟨z,hz,eq⟩ := BaseChange.close (H.joinedTrace J F) (Relocate.trace G H.second)
      (G.H.tube i) hx
    obtain ⟨a,ha,ea⟩ := H.laterSupport pull sep i z hz
    have e : a = x := li.injective (ea.trans (eq.trans (H.cylinderBase J x)))
    exact e ▸ ha.1
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

structure Ends where
  start : ProductRegion W.X
  finish : ProductRegion W.X
  bottom : IsEnd (patches W.smooth.smoothStructure.val) ∅ E.low (range E.e) start
  top : IsEnd (patches W.smooth.smoothStructure.val) ∅ E.high (range E.e) finish
  exterior : ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
    ∀ x ∉ ⋃ i, H.tubes J F i, ∀ t : I,
      (∃ y : ↥start.base, y.val = H.cylinder J (x,0) ∧
        ∀ u : I, u.val = a*t.val → start.map (y,t) = H.cylinder J (x,u)) ∧
      (∃ y : ↥finish.base, y.val = H.cylinder J (x,1) ∧
        ∀ u : I, u.val = 1-a*t.val → finish.map (y,t) = H.cylinder J (x,u))

theorem joinedLow : (H.joinedTrace J F).low = E.low :=
  congrArg Set.range (funext (H.cylinderBase J))

theorem joinedHigh : (H.joinedTrace J F).high = E.high :=
  highOfLines F (H.joinedTrace J F) (Equiv.refl A.X)
    (fun _ _ => rfl) (H.free F) (by
      rintro x z ⟨y,h,g⟩; exact H.cylinderLines J x y z h g)

theorem joinedRegion : (H.joinedTrace J F).region = range E.e := H.cylinderRegion J

def rounding (ends : H.Ends J F) : LocalRounding (H.joinedTrace J F) where
  dim := D.H.dim
  level := H.rawLevel J F _ _
  tube := H.tubes J F
  room := H.tubeRoom J F
  apart := H.tubeApart J F
  inside := fun i => by
    change Disjoint _ (boundary A.smooth)
    rw [show boundary A.smooth = ∅ from A.closed.2]; exact disjoint_empty _
  block := fun i => Classical.choice (H.localBlock J F i)
  start := ends.start
  finish := ends.finish
  bottom := by rw [H.joinedLow,H.joinedRegion]; exact ends.bottom
  top := by rw [H.joinedHigh,H.joinedRegion]; exact ends.top
  exterior := ends.exterior

end Absorption.Pair

namespace EndCollar
open Filter SmoothManifolds.ModelData Absorption
open scoped ContDiff

theorem mulPlot {n} {s : Set (Euclidean n)} {x : s} {u v : s → ℝ}
    (h : ambient id s u x) (p : 0 < u x) :
    ambient id s v x ↔ ambient id s (fun y => u y * v y) x := by
  constructor
  · exact fun g => realPair h g (g := fun z => z.1*z.2) (by fun_prop)
  intro g
  have i : ambient id s (fun y => (u y)⁻¹) x := by
    obtain ⟨O,o,m,a,c,e⟩ := h
    have pos : 0 < a x.val := (show a x.val = u x from e.eq_of_nhds).symm ▸ p
    let V := O ∩ {y | 0 < a y}
    have op : IsOpen V := c.continuousOn.isOpen_inter_preimage o isOpen_Ioi
    exact ⟨V,op,⟨m,pos⟩,fun y => (a y)⁻¹,(c.mono inter_subset_left).inv
      (fun _ hy => ne_of_gt hy.2),e.mono fun _ eq => congrArg Inv.inv eq⟩
  obtain ⟨O,o,m,a,c,e⟩ := realPair i g (g := fun z => z.1*z.2) (by fun_prop)
  refine ⟨O,o,m,a,c,?_⟩
  have cu : ContinuousAt u x := CollarComparison.scalar_cont h
  filter_upwards [e,cu.eventually (isOpen_Ioi.eventually_mem p)] with y eq hy
  exact eq.trans (inv_mul_cancel_left₀ (ne_of_gt hy) _)

def SmoothSpeed (A : Closed.{0} d) (v : A.X → ℝ) : Prop :=
  Continuous v ∧ ∀ {n} (s : Set (Euclidean n)) (f : s → A.X) t,
    charts A.smooth s f t → ambient id s (v ∘ f) t

theorem shortenVariable {a : A.X → W.X} (ea : IsEmbedding a)
    (pa : ∀ x, matchesAt (charts A.smooth) (tests (patches W.smooth.smoothStructure.val)) a x)
    {R : ProductRegion W.X} {Y : Set W.X}
    (h : IsEnd (patches W.smooth.smoothStructure.val) ∅ (range a) Y R)
    {v : A.X → ℝ} (sv : SmoothSpeed A v) (pos : ∀ x, 0 < v x) (le : ∀ x, v x ≤ 1) :
    ∃ S : ProductRegion W.X,
      IsEnd (patches W.smooth.smoothStructure.val) ∅ (range a) Y S ∧
      ∀ x (p : ↥R.base), p.val = a x → ∃ q : ↥S.base, q.val = a x ∧
        ∀ t u : I, u.val = v x*t.val → S.map (q,t) = R.map (p,u) := by
  let := A.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  have cp : IsCompact R.base := by rw [h.1]; exact isCompact_range ea.continuous
  letI := isCompact_iff_compactSpace.mp cp
  choose b hb using fun p : ↥R.base => (show p.val ∈ range a by rw [← h.1]; exact p.property)
  have cb : Continuous b := ea.isInducing.continuous_iff.mpr
    (show Continuous (a ∘ b) by rw [show a ∘ b = Subtype.val from funext hb]; exact continuous_subtype_val)
  let j : ↥R.base × I → ↥R.base × I := fun p => (p.1,⟨v (b p.1)*p.2.val,
    mul_nonneg (pos _).le p.2.property.1,
    (mul_le_of_le_one_right (pos _).le p.2.property.2).trans (le _)⟩)
  have cj : Continuous j := continuous_fst.prodMk
    (((sv.1.comp (cb.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have ej : IsEmbedding j := (cj.isClosedEmbedding (by
    rintro ⟨p,t⟩ ⟨q,u⟩ eq
    obtain rfl : p = q := congrArg Prod.fst eq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (pos (b p)).ne'
      (congrArg (fun z => z.2.val) eq))))).isEmbedding
  let S : ProductRegion W.X := {
    base := R.base
    map := R.map ∘ j
    emb := R.emb.comp ej
    zero := fun p => (congrArg R.map (show j (p,0) = (p,0) from
      Prod.ext rfl (Subtype.ext (mul_zero _)))).trans (R.zero p) }
  refine ⟨S,⟨h.1,?_,(range_comp_subset_range j R.map).trans h.2.2.1,?_,fun _ => Iff.rfl⟩,?_⟩
  · intro p n s f t _
    refine Iff.trans ?_ (h.2.1 _ n s (j ∘ f) t rfl)
    apply and_congr_right
    intro l
    have eq : a ∘ (b ∘ Prod.fst ∘ f) = Subtype.val ∘ Prod.fst ∘ f := funext fun _ => hb _
    have pb := pa _ n s (b ∘ Prod.fst ∘ f) t rfl
    rw [eq] at pb
    exact mulPlot (v := Subtype.val ∘ Prod.snd ∘ f) (sv.2 _ _ _ (pb.mpr l)) (pos _)
  · intro y hy
    let p : ↥R.base := ⟨y,h.1.symm ▸ hy⟩
    apply nhdsWithin_le_of_mem (h.2.2.2.1 y hy)
    have mem : range j ∈ 𝓝 (p, (0:I)) := by
      have near := (isOpen_lt (continuous_subtype_val.comp continuous_snd)
        (sv.1.comp (cb.comp continuous_fst))).mem_nhds
          (show (p,(0:I)).2.val < v (b p) from pos _)
      filter_upwards [near] with z hz
      have lt : z.2.val < v (b z.1) := hz
      let t : I := ⟨_,div_nonneg z.2.property.1 (pos (b z.1)).le,(div_le_one (pos _)).mpr lt.le⟩
      exact ⟨(z.1,t),Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ (pos _).ne'))⟩
    have g := R.emb.image_mem_nhdsWithin mem
    rw [R.zero] at g
    change range (R.map ∘ j) ∈ _
    rw [range_comp]
    exact g
  · intro x p hp
    have ex : b p = x := ea.injective ((hb p).trans hp)
    refine ⟨p,hp,fun t u hu => congrArg R.map (show j (p,t) = (p,u) from
      Prod.ext rfl (Subtype.ext ?_))⟩
    exact (congrArg (fun y => v y*t.val) ex).trans hu.symm

end EndCollar
namespace EndCollar
open Filter SmoothManifolds.ModelData Absorption
open scoped ContDiff
open Classical

theorem transportSpeed (l : Batch k q L r f) {v : M.X → ℝ} (sm : SmoothSpeed M v)
    {P : Set M.X} (cp : IsCompact P) (b : ↥P → A.X) (rel : ∀ y, f (b y) y.val)
    (c : ℝ) (away : ∀ y ∉ P, v y = c) :
    ∃ w : A.X → ℝ, SmoothSpeed A w ∧ (∀ x y, f x y → w x = v y) ∧
      ∀ x, w x = c ∨ ∃ y, w x = v y := by
  let := A.smooth.topologicalManifold.hausdorff
  letI := isCompact_iff_compactSpace.mp cp
  obtain ⟨F⟩ := Labels.outerFaces l id
  obtain ⟨e,he,_⟩ := F.transport
  obtain ⟨rev⟩ := l.reverse
  have op : IsOpen F.oldOutside := by
    unfold Labels.OuterFaces.oldOutside
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (F.lower i).emb.continuous).isClosed).isOpen_compl
  let w := fun x => if h : x ∈ F.oldOutside then v (e ⟨x,h⟩).val else c
  have val (x y) (xy : f x y) : w x = v y := by
    have hx : x ∈ F.oldOutside := (F.domain x).mp ⟨y,xy⟩
    exact (dif_pos hx).trans (congrArg v (rev.unique (he ⟨x,hx⟩) xy))
  have localC (x) (hx : x ∉ F.oldOutside) : w =ᶠ[𝓝 x] fun _ => c := by
    have cb := (Labels.graphContinuous l b Subtype.val rel).mpr continuous_subtype_val
    have nx : x ∉ range b := by
      rintro ⟨z,rfl⟩
      exact hx ((F.domain _).mp ⟨_,rel z⟩)
    filter_upwards [(isCompact_range cb).isClosed.isOpen_compl.mem_nhds nx] with y hy
    by_cases a : y ∈ F.oldOutside
    · let z := e ⟨y,a⟩
      exact (val _ _ (he ⟨y,a⟩)).trans (away z.val fun hz =>
        hy ⟨⟨z.val,hz⟩,l.unique (rel _) (he ⟨y,a⟩)⟩)
    exact dif_neg a
  refine ⟨w,⟨continuous_iff_continuousAt.mpr ?_,?_⟩,val,?_⟩
  · intro x
    by_cases hx : x ∈ F.oldOutside
    · have eq : w ∘ (Subtype.val : F.oldOutside → A.X) = v ∘ Subtype.val ∘ e :=
        funext fun z => val _ _ (he z)
      exact op.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
        (show ContinuousAt (w ∘ Subtype.val) (⟨x,hx⟩ : F.oldOutside) by
          rw [eq]; exact (sm.1.comp (continuous_subtype_val.comp e.continuous)).continuousAt)
    exact continuousAt_const.congr (localC x hx).symm
  · intro n s u t hu
    by_cases hx : u t ∈ F.oldOutside
    · let j : s → F.oldOutside := fun y =>
        if h : u y ∈ F.oldOutside then ⟨u y,h⟩ else ⟨u t,hx⟩
      have ej : Subtype.val ∘ j =ᶠ[𝓝 t] u := by
        filter_upwards [hu.1.eventually (op.eventually_mem hx)] with y hy
        simp [j,hy]
      have ph := (Labels.graphPlots l (Subtype.val ∘ j) (Subtype.val ∘ e ∘ j)
        (fun y => he (j y)) t).mp (CollarComparison.charts_congr hu ej.symm)
      obtain ⟨U,o,m,a,d,h⟩ := sm.2 _ _ _ ph
      exact ⟨U,o,m,a,d,h.trans (ej.mono fun y hy =>
        (val _ _ (he (j y))).symm.trans (congrArg w hy))⟩
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => c,contDiffOn_const,
      ((localC _ hx).comp_tendsto hu.1).symm⟩
  · intro x
    by_cases h : x ∈ F.oldOutside
    · exact .inr ⟨_,val _ _ (he ⟨x,h⟩)⟩
    exact .inl (dif_neg h)

end EndCollar
namespace EndCollar

theorem expand {R : ProductRegion W.X} {Y V U K : Set W.X}
    (h : IsEnd (patches W.smooth.smoothStructure.val) ∅ Y V R)
    (sub : V ⊆ U) (cover : U ⊆ V ∪ K) (ck : IsClosed K) (dis : Disjoint Y K) :
    IsEnd (patches W.smooth.smoothStructure.val) ∅ Y U R := by
  refine ⟨h.1,h.2.1,h.2.2.1.trans sub,?_,h.2.2.2.2⟩
  intro y hy
  apply nhdsWithin_le_of_mem (s := V) _ (h.2.2.2.1 y hy)
  exact Filter.mem_of_superset (inter_mem_nhdsWithin U
    (ck.isOpen_compl.mem_nhds (disjoint_left.mp dis hy)))
    (fun _ hx => (cover hx.1).resolve_right hx.2)

end EndCollar
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

theorem startProduct :
    ∃ S : ProductRegion W.X,
      IsEnd (patches W.smooth.smoothStructure.val) ∅ E.low (range E.e) S ∧
      ∀ z ∉ ⋃ i, D.H.tube i, ∀ t : I,
        ∃ p : ↥S.base, p.val = (Relocate.trace D H.first).cyl (z,0) ∧
          ∀ u : I, u.val = H.down.scale*t.val →
            S.map (p,t) = (Relocate.trace D H.first).cyl (z,u) := by
  have h := D.H.bottom
  rw [D.region] at h
  obtain ⟨S,ends,eq⟩ := Relocate.transportEnd H.first h
  have l : Relocate.move (E.restrict cut.left) H.first '' D.T.low = E.low := by
    rw [D.low]
    unfold Place.low
    rw [← range_comp]
    exact congrArg Set.range (funext fun x =>
      (Relocate.onBody _).trans ((H.leftFix _ (.inl (mem_range_self x))).trans
        (congrArg E.e (congrFun cut.base x))))
  rw [l] at ends
  refine ⟨S,?_,?_⟩
  · let := R.compact
    let := W.smooth.topologicalManifold.hausdorff
    apply EndCollar.expand (K := range (E.restrict cut.right).e) ends
    · rw [← H.coverBody]; exact subset_union_left
    · have sub : range (E.restrict cut.left).e ⊆ range H.first.e := by
        change _ ⊆ range H.left.shift.map
        rw [← H.fit.same,H.left.shift.image]; exact subset_union_left
      rintro _ ⟨x,rfl⟩
      rcases (show x ∈ range cut.i ∪ range cut.j by rw [cut.cover]; trivial) with
        ⟨y,rfl⟩|⟨y,rfl⟩
      · exact .inl (sub (mem_range_self _))
      · exact .inr (mem_range_self _)
    · exact (isCompact_range (E.restrict cut.right).emb.continuous).isClosed
    · apply disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,ey⟩
      have a : cut.i (L.incoming.map x) = cut.j y :=
        (congrFun cut.base x).trans (E.emb.injective ey.symm)
      obtain ⟨z,hz,_⟩ := (cut.meet _ _).mp a
      exact disjoint_left.mp L.separate (mem_range_self x) ⟨z,Subtype.ext hz⟩
  · intro z hz t
    obtain ⟨p,hp,b⟩ := (H.downRate z hz t).1
    obtain ⟨q,eq',map⟩ := eq p
    exact ⟨q,eq'.trans (congrArg _ hp),fun u hu => (map t).trans (congrArg _ (b u hu))⟩

theorem finishProduct :
    ∃ S : ProductRegion W.X,
      IsEnd (patches W.smooth.smoothStructure.val) ∅ E.high (range E.e) S ∧
      ∀ z ∉ ⋃ i, G.H.tube i, ∀ t : I,
        ∃ p : ↥S.base, p.val = (Relocate.trace G H.second).cyl (z,1) ∧
          ∀ u : I, u.val = 1-H.up.scale*t.val →
            S.map (p,t) = (Relocate.trace G H.second).cyl (z,u) := by
  have h := G.H.top
  rw [G.region] at h
  obtain ⟨S,ends,eq⟩ := Relocate.transportEnd H.second h
  have l : Relocate.move (E.restrict cut.right) H.second '' G.T.high = E.high := by
    rw [G.high]
    unfold Place.high
    rw [← range_comp]
    exact congrArg Set.range (funext fun x =>
      (Relocate.onBody _).trans ((H.rightFix _ (.inl (mem_range_self x))).trans
        (congrArg E.e (congrFun cut.top x))))
  rw [l] at ends
  refine ⟨S,?_,?_⟩
  · let := L.compact
    let := W.smooth.topologicalManifold.hausdorff
    apply EndCollar.expand (K := range (E.restrict cut.left).e) ends
    · rw [← H.coverBody]; exact subset_union_right
    · have sub : range (E.restrict cut.right).e ⊆ range H.second.e := by
        change _ ⊆ range H.right.shift.map
        rw [H.right.shift.image]; exact subset_union_left
      rintro _ ⟨x,rfl⟩
      rcases (show x ∈ range cut.i ∪ range cut.j by rw [cut.cover]; trivial) with
        ⟨y,rfl⟩|⟨y,rfl⟩
      · exact .inr (mem_range_self _)
      · exact .inl (sub (mem_range_self _))
    · exact (isCompact_range (E.restrict cut.left).emb.continuous).isClosed
    · apply disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,ey⟩
      have a : cut.i y = cut.j (R.outgoing.map x) :=
        (E.emb.injective ey).trans (congrFun cut.top x).symm
      obtain ⟨z,_,hz⟩ := (cut.meet _ _).mp a
      exact disjoint_left.mp R.separate ⟨z,Subtype.ext hz⟩ (mem_range_self x)
  · intro z hz t
    obtain ⟨p,hp,b⟩ := (H.upRate z hz t).2
    obtain ⟨q,eq',map⟩ := eq p
    exact ⟨q,eq'.trans (congrArg _ hp),fun u hu => (map t).trans (congrArg _ (b u hu))⟩

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
open Real EndCollar SmoothManifolds
open scoped ContDiff
def speed (y) := Profile.speed H.ratio (1 - (H.η y).val)

theorem speedPos (y) : 0 < H.speed y := (Profile.speedBounds H.ratioPos _).1

theorem speedLe (y) : H.speed y ≤ max H.ratio 1 := (Profile.speedBounds H.ratioPos _).2

theorem speedLeft {y} (a : y ∉ H.P) : H.speed y = H.ratio := by
  have hv : H.v.val y = 0 := Classical.byContradiction fun ne =>
    a (interior_subset (H.v.small (subset_closure ne)))
  have h : 3*(1-(H.η y).val)-1 ≤ 0 := by linarith [H.rightWt y]
  simp [speed,Profile.speed,smoothTransition.zero_of_nonpos h]

theorem speedRight {y} (a : y ∉ H.Q) : H.speed y = 1 := by
  have hw : H.w.val y = 0 := Classical.byContradiction fun ne =>
    a (interior_subset (H.w.small (subset_closure ne)))
  have h : 1 ≤ 3*(1-(H.η y).val)-1 := by linarith [H.leftWt y]
  simp [speed,Profile.speed,smoothTransition.one_of_one_le h]

theorem speedSmooth : SmoothSpeed M H.speed := by
  have sm : ContDiff ℝ ∞ (fun t => Profile.speed H.ratio (1-t)) := by
    have c : ContDiff ℝ ∞ (fun t : ℝ => smoothTransition (3*(1-t)-1)) :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact ((contDiff_const.sub c).mul contDiff_const).add c
  refine ⟨sm.continuous.comp H.continuousEta,?_⟩
  intro n s u t h
  have p := RegularSlab.scalarPlot (S := M.smooth) (f := fun y => (H.η y).val) H.smooth h
  exact realPair p p (g := fun z => Profile.speed H.ratio (1-z.1)) (sm.comp contDiff_fst)

theorem faceSpeeds :
    ∃ (a : A.X → ℝ) (b : B.X → ℝ), SmoothSpeed A a ∧ SmoothSpeed B b ∧
      (∀ x, 0 < a x ∧ a x ≤ max H.ratio 1) ∧
      (∀ z, 0 < b z ∧ b z ≤ max H.ratio 1) ∧
      (∀ x y, f x y → a x = H.speed y) ∧ (∀ y z, g y z → b z = H.speed y) := by
  obtain ⟨a,sa,ea,va⟩ := transportSpeed l H.speedSmooth H.cp H.x (fun p => (H.pred p).2)
    H.ratio (fun _ => H.speedLeft)
  obtain ⟨rev⟩ := h.reverse
  obtain ⟨b,sb,eb,vb⟩ := transportSpeed rev H.speedSmooth H.cq H.z (fun q => (H.succ q).2)
    1 (fun _ => H.speedRight)
  refine ⟨a,b,sa,sb,?_,?_,ea,fun y z => eb z y⟩
  · intro x
    rcases va x with e|⟨y,e⟩
    · rw [e]; exact ⟨H.ratioPos,le_max_left _ _⟩
    rw [e]; exact ⟨H.speedPos _,H.speedLe _⟩
  · intro z
    rcases vb z with e|⟨y,e⟩
    · rw [e]; exact ⟨one_pos,le_max_right _ _⟩
    rw [e]; exact ⟨H.speedPos _,H.speedLe _⟩

/-- The paired outer products will be shortened by speed/up.scale
times one common factor. -/
structure Short (a : ℝ) : Prop where
  pos : 0 < a
  small : a < 1/2
  weight : max H.ratio 1 * a ≤ H.up.scale
  left : H.ratio*a ≤ H.left.b/2
  right : 1/H.ratio*a ≤ H.right.b/2
  affine : ∀ y, (H.clock y).AffineEnds (H.speed y) a

theorem shortExists : ∃ a, H.Short a := by
  obtain ⟨δ,p,e⟩ := H.ends
  have r := H.ratioPos
  have i := H.left.hb
  have j := H.right.hb
  have u := H.up.pos
  let a := min δ (min (1/4) (min (H.up.scale / max H.ratio 1)
    (min ((H.left.b/2)/H.ratio) ((H.right.b/2)/(1/H.ratio)))))
  have pos : 0 < a := by unfold a; positivity
  have ha : a ≤ a := le_rfl
  conv_rhs at ha => unfold a
  simp only [le_min_iff] at ha
  obtain ⟨d,l,m,b,c⟩ := ha
  refine ⟨a,pos,by linarith,?_,?_,?_,fun y t ht => e y t (ht.trans d)⟩
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp m
  · rw [mul_comm]; exact (le_div_iff₀ r).mp b
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp c
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)

structure RegularLine (H : Pair D G) (x : A.X) (y : M.X) (z : B.X) where
  xy : f x y
  yz : g y z
  d : D.T.N.X
  e : G.T.N.X
  left : D.T.cyl (d,0) = (E.restrict cut.left).e (L.incoming.map x)
  middle : D.T.cyl (d,1) = (E.restrict cut.left).e (L.outgoing.map y)
  middle' : G.T.cyl (e,0) = (E.restrict cut.right).e (R.incoming.map y)
  right : G.T.cyl (e,1) = (E.restrict cut.right).e (R.outgoing.map z)
  firstOut : d ∉ ⋃ i, D.H.tube i
  secondOut : e ∉ ⋃ i, G.H.tube i

variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem regularLine (x : A.X) (hx : x ∉ ⋃ i, H.tubes J F i) :
    ∃ y z, Nonempty (H.RegularLine x y z) := by
  have no : x ∉ ⋃ i, range (F.lower i).a := fun h => hx
    (iUnion_mono (fun i => (H.tubeRoom J F i).2) h)
  obtain ⟨z,y,xy,yz⟩ := (F.domain x).mpr no
  obtain ⟨u,_,u0,u1⟩ := (D.marked.2.2.2.2.2.2.1 _ _).mp xy
  obtain ⟨v,_,v0,v1⟩ := (G.marked.2.2.2.2.2.2.1 _ _).mp yz
  refine ⟨y,z,⟨⟨xy,yz,u,v,u0.symm,u1.symm,v0.symm,v1.symm,?_,?_⟩⟩⟩
  · intro hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    apply hx
    apply mem_iUnion.mpr
    refine ⟨i.castAdd s,?_⟩
    rw [tubes,Fin.append_left]
    exact ⟨_,hi,(H.leftBase u0.symm).trans (H.cylinderBase J x).symm⟩
  · intro hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    have nq : y ∉ H.Q := by
      intro h
      have eq : H.top.coord ⟨y,h⟩ = v := congrArg Prod.fst
        (G.T.cylinder.injective ((H.top.lower ⟨y,h⟩).trans v0))
      exact H.top.outside ⟨y,h⟩ i (subset_closure (eq.symm ▸ hi))
    apply hx
    apply mem_iUnion.mpr
    refine ⟨i.natAdd r,?_⟩
    rw [tubes,Fin.append_right]
    refine ⟨v,hi,(congrArg (Relocate.move _ H.second) v0.symm).trans ?_⟩
    rw [Function.comp_apply,Relocate.onBody]
    exact (H.lowerOutside nq xy).trans (H.cylinderBase J x).symm

variable {H} {x : A.X} {y : M.X} {z : B.X} (L₀ : H.RegularLine x y z)

theorem RegularLine.down (p : ↥H.P) (hp : p.val = y) : H.bottom.coord p = L₀.d := by
  subst y
  exact congrArg Prod.fst (D.T.cylinder.injective ((H.bottom.upper p).trans L₀.middle.symm))

theorem RegularLine.up (q : ↥H.Q) (hq : q.val = y) : H.top.coord q = L₀.e := by
  subst y
  exact congrArg Prod.fst (G.T.cylinder.injective ((H.top.lower q).trans L₀.middle'.symm))

theorem RegularLine.byFirst (hp : y ∉ H.P) (t : I) :
    H.cylinder J (x,t) = (Relocate.trace D H.first).cyl (L₀.d,t) := by
  have no : L₀.d ∉ range H.bottom.coord := by
    rintro ⟨p,he⟩
    have ex : H.x p = x := D.incoming.injective ((H.bottom.lower p).symm.trans
      ((congrArg (fun a => D.T.cyl (a,0)) he).trans L₀.left))
    obtain ⟨rev⟩ := l.reverse
    have ey : p.val = y := rev.unique (H.pred p).2 (ex.symm ▸ L₀.xy)
    exact hp (ey ▸ p.property)
  exact H.onLine J (.inl ⟨_,no,rfl⟩) (H.leftBase L₀.left) t

theorem RegularLine.bySecond (hq : y ∉ H.Q) (t : I) :
    H.cylinder J (x,t) = (Relocate.trace G H.second).cyl (L₀.e,t) := by
  apply H.secondModel J x y _ L₀.xy _ L₀.middle'
  have hw : H.w.val y = 0 := Classical.byContradiction fun ne =>
    hq (interior_subset (H.w.small (subset_closure ne)))
  change (H.η y).val < 1/3
  linarith [H.leftWt y]

include L₀ in
theorem RegularLine.byCommon (hp : y ∈ H.P) (hq : y ∈ H.Q) (t : I) :
    H.cylinder J (x,t) = H.column J ⟨y,hp,hq⟩ t := by
  let k : H.common := ⟨y,hp,hq⟩
  exact H.onLine J (.inr (.inr ⟨k,rfl⟩)) ((H.commonBase J k).trans
    (congrArg (E.e ∘ C.incoming.map) (l.unique (H.pred _).2 L₀.xy))) t
end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
open Real
variable {H} {x : A.X} {y : M.X} {z : B.X} (L₀ : H.RegularLine x y z)

theorem RegularLine.earlyTime (p : ↥H.P) (hp : p.val = y)
    (v : I) (hv : v.val ≤ H.down.scale) :
    (Relocate.trace D H.first).cyl (L₀.d,v) =
      H.fit.left.e (H.down.map (p,unitInterval.symm v)) := by
  have tail : H.down.scale ≤ (unitInterval.symm v).val := by
    change _ ≤ 1-v.val
    linarith [H.down.small]
  exact ((H.leftTail p _ tail).symm.trans ((H.downEqFirst p _).trans
    (by rw [unitInterval.symm_symm,L₀.down p hp]))).symm

theorem RegularLine.lateTime (q : ↥H.Q) (hq : q.val = y)
    (v : I) (hv : 1-v.val ≤ H.up.scale) :
    (Relocate.trace G H.second).cyl (L₀.e,v) =
      (E.restrict cut.right).e (H.up.map (q,v)) := by
  have tail : H.up.scale ≤ v.val := by linarith [H.up.small]
  exact ((H.rightTail q v tail).symm.trans ((H.upEqSecond q v).trans
    (by rw [L₀.up q hq]))).symm

theorem RegularLine.leftCollar (u t : I) (e : u.val = H.down.scale*t.val) :
    D.T.cyl (L₀.d,unitInterval.symm u) =
      (E.restrict cut.left).e (H.fit.lower.map (y,t)) := by
  obtain ⟨p,hp,eq⟩ := (H.downRate _ L₀.firstOut t).2
  exact (eq _ (congrArg (fun v : ℝ => 1-v) e)).symm.trans
    (H.fit.lower.placed y t p (hp.trans L₀.middle)).symm

theorem RegularLine.rightCollar (u t : I) (e : u.val = H.up.scale*t.val) :
    G.T.cyl (L₀.e,u) = (E.restrict cut.right).e (H.fit.upper.map (y,t)) := by
  obtain ⟨p,hp,eq⟩ := (H.upRate _ L₀.secondOut t).1
  exact (eq _ e).symm.trans (H.fit.upper.placed y t p (hp.trans L₀.middle')).symm

theorem RegularLine.pushRight (hp : y ∈ H.P) (hq : y ∉ H.Q)
    (u v : I) (hu : u.val ≤ H.up.scale)
    (hv : v.val = 1/H.ratio*u.val) (small : v.val ≤ H.right.b/2) :
    (Relocate.trace G H.second).cyl (L₀.e,u) =
      H.fit.left.e (H.down.map (⟨y,hp⟩,unitInterval.symm v)) := by
  let t : I := ⟨_,div_nonneg u.property.1 H.up.pos.le,(div_le_one H.up.pos).mpr hu⟩
  let p : ↥H.P := ⟨y,hp⟩
  have hw : H.w.val y = 0 := Classical.byContradiction fun ne =>
    hq (interior_subset (H.w.small (subset_closure ne)))
  have h : 1 ≤ H.v.val y := by rw [H.rightWt]; linarith [H.leftWt y]
  have e : -H.down.scale*t.val = -v.val := by
    rw [hv,ratio,one_div,inv_div]
    change -H.down.scale*(u.val/H.up.scale) = _
    ring
  have eq : movedTime H.down.pos H.right.hb H.right.ba (H.v.val y) t =
      after H.down.pos (unitInterval.symm v) := by
    apply Subtype.ext
    change advance _ (_, -H.down.scale*t.val) = 1-v.val
    rw [e,advance_end H.right.hb _ _ (by linarith),smoothTransition.one_of_one_le h]
    ring
  refine (congrArg (Relocate.move _ H.second)
    (L₀.rightCollar u t (mul_div_cancel₀ _ H.up.pos.ne').symm)).trans ?_
  rw [Relocate.onBody]
  refine (H.right.shift.slide p t).trans ?_
  exact (congrArg (fun s => H.right.shift.band.map (p,s)) eq).trans (H.right.shift.band.right p _)

theorem RegularLine.pushLeft (hp : y ∉ H.P) (hq : y ∈ H.Q)
    (u v : I) (hu : u.val ≤ H.down.scale)
    (hv : 1-v.val = H.ratio*u.val) (small : 1-v.val ≤ H.left.b/2) :
    (Relocate.trace D H.first).cyl (L₀.d,unitInterval.symm u) =
      (E.restrict cut.right).e (H.up.map (⟨y,hq⟩,v)) := by
  let t : I := ⟨_,div_nonneg u.property.1 H.down.pos.le,(div_le_one H.down.pos).mpr hu⟩
  let q : ↥H.Q := ⟨y,hq⟩
  have hw : H.v.val y = 0 := Classical.byContradiction fun ne =>
    hp (interior_subset (H.v.small (subset_closure ne)))
  have h : 1 ≤ H.w.val y := by rw [H.leftWt]; linarith [H.rightWt y]
  have e : -H.up.scale*t.val = -(1-v.val) := by
    rw [hv,ratio]
    change -H.up.scale*(u.val/H.down.scale) = _
    ring
  have eq : movedTime H.up.pos H.left.hb H.left.ba (H.w.val y) t =
      after H.up.pos v := by
    apply Subtype.ext
    change advance _ (_, -H.up.scale*t.val) = v.val
    rw [e,advance_end H.left.hb _ _ (by linarith),smoothTransition.one_of_one_le h]
    ring
  refine (congrArg (Relocate.move _ H.first)
    (L₀.leftCollar u t (mul_div_cancel₀ _ H.down.pos.ne').symm)).trans ?_
  rw [Relocate.onBody]
  refine (H.left.shift.slide q t).trans ?_
  exact (congrArg (fun s => H.left.shift.band.map (q,s)) eq).trans (H.left.shift.band.right q _)

end Absorption.Pair
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable {H} {x : A.X} {y : M.X} {z : B.X} (L₀ : H.RegularLine x y z)
  (J : BandMap H.ratioPos H.downPart H.upPart) {a : ℝ} (ha : H.Short a)

include ha in
theorem RegularLine.matchStart (u v : I) (hu : u.val ≤ a)
    (hv : v.val = H.speed y/H.ratio*u.val) (small : v.val ≤ H.down.scale) :
    H.cylinder J (x,u) = (Relocate.trace D H.first).cyl (L₀.d,v) := by
  by_cases hp : y ∈ H.P
  · rw [L₀.earlyTime ⟨y,hp⟩ rfl v small]
    by_cases hq : y ∈ H.Q
    · let m : H.common := ⟨y,hp,hq⟩
      rw [L₀.byCommon J hp hq u]
      refine (congrArg J.map (show H.changeTime (m,u) =
        (m,before H.ratioPos (unitInterval.symm v)) from Prod.ext rfl (Subtype.ext ?_))).trans
          (J.left m _)
      change (H.clock y).val u.val = -H.ratio*(1-v.val)
      rw [(ha.affine y _ hu).1,hv]
      have := H.ratioPos
      field_simp
      <;> ring
    rw [L₀.bySecond J hq u]
    rw [H.speedRight hq] at hv
    exact L₀.pushRight hp hq u v
      (hu.trans ((le_mul_of_one_le_left ha.pos.le (le_max_right _ _)).trans ha.weight))
      hv (hv.le.trans ((mul_le_mul_of_nonneg_left hu
        (one_div_pos.mpr H.ratioPos).le).trans ha.right))
  rw [H.speedLeft hp,div_self H.ratioPos.ne',one_mul] at hv
  rw [show v = u from Subtype.ext hv]
  exact L₀.byFirst J hp u

include ha in
theorem RegularLine.matchFinish (u v : I) (hu : u.val ≤ a)
    (hv : 1-v.val = H.speed y*u.val) (small : 1-v.val ≤ H.up.scale) :
    H.cylinder J (x,unitInterval.symm u) = (Relocate.trace G H.second).cyl (L₀.e,v) := by
  by_cases hq : y ∈ H.Q
  · rw [L₀.lateTime ⟨y,hq⟩ rfl v small]
    by_cases hp : y ∈ H.P
    · let m : H.common := ⟨y,hp,hq⟩
      rw [L₀.byCommon J hp hq (unitInterval.symm u)]
      refine (congrArg J.map (show H.changeTime (m,unitInterval.symm u) =
        (m,after H.ratioPos v) from Prod.ext rfl (Subtype.ext ?_))).trans
          (J.right m v)
      change (H.clock y).val (1-u.val) = v.val
      rw [(ha.affine y _ hu).2]
      linarith
    rw [L₀.byFirst J hp (unitInterval.symm u)]
    rw [H.speedLeft hp] at hv
    have lt : a ≤ H.down.scale := by
      apply (mul_le_mul_iff_right₀ H.ratioPos).mp
      have eq : H.ratio*H.down.scale = H.up.scale := div_mul_cancel₀ _ H.down.pos.ne'
      rw [eq]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.pos.le).trans ha.weight
    exact L₀.pushLeft hp hq u v (hu.trans lt) hv
      (hv.le.trans ((mul_le_mul_of_nonneg_left hu H.ratioPos.le).trans ha.left))
  rw [H.speedRight hq,one_mul] at hv
  have eq : v = unitInterval.symm u := Subtype.ext (show v.val = 1-u.val by linarith)
  rw [eq]
  exact L₀.bySecond J hq _

end Absorption.Pair

namespace EndCollar
open Absorption

theorem adjusted {a : A.X → W.X} (ea : IsEmbedding a)
    (pa : ∀ x, matchesAt (charts A.smooth) (tests (patches W.smooth.smoothStructure.val)) a x)
    {R : ProductRegion W.X} {Y : Set W.X}
    (h : IsEnd (patches W.smooth.smoothStructure.val) ∅ (range a) Y R)
    {v : A.X → ℝ} (sv : SmoothSpeed A v) {m b c : ℝ}
    (bounds : ∀ x, 0 < v x ∧ v x ≤ m) (pb : 0 < b) (pc : 0 < c) (small : m*b ≤ c) :
    ∃ S : ProductRegion W.X,
      IsEnd (patches W.smooth.smoothStructure.val) ∅ (range a) Y S ∧
      ∀ x (t : I), ∃ (u : I) (q : ↥S.base), u.val = b/c*v x*t.val ∧ q.val = a x ∧
        ∀ p : ↥R.base, p.val = a x → S.map (q,t) = R.map (p,u) := by
  let w := fun x => b/c*v x
  have sw : SmoothSpeed A w := ⟨continuous_const.mul sv.1,
    fun s f t hf => realScale (sv.2 _ _ _ hf) _⟩
  have pos (x) : 0 < w x := mul_pos (div_pos pb pc) (bounds x).1
  have le (x) : w x ≤ 1 := by
    unfold w
    rw [div_mul_eq_mul_div,div_le_one pc,mul_comm]
    exact (mul_le_mul_of_nonneg_right (bounds x).2 pb.le).trans small
  obtain ⟨S,e,k⟩ := shortenVariable ea pa h sw pos le
  refine ⟨S,e,?_⟩
  intro x t
  let p : ↥R.base := ⟨a x,by rw [h.1]; exact mem_range_self x⟩
  obtain ⟨q,eq,hq⟩ := k x p rfl
  let u : I := ⟨w x*t.val,mul_nonneg (pos _).le t.property.1,
    (mul_le_of_le_one_right (pos _).le t.property.2).trans (le x)⟩
  exact ⟨u,q,rfl,eq,fun z hz => (hq t u rfl).trans
    (congrArg (fun y => R.map (y,u)) (Subtype.ext hz.symm))⟩
end EndCollar
namespace Absorption.Pair
variable {cut : Cut L R C} {l : Batch k q L r f} {h : Batch k q R s g}
  {E : Place (patches W.smooth.smoothStructure.val) C}
  {U : Set A.X} {V : Set M.X}
  {D : Child W l (E.restrict cut.left) U}
  {G : Child W h (E.restrict cut.right) V}
  (H : Pair D G)
variable (J : BandMap H.ratioPos H.downPart H.upPart)
  {apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)}
  (F : Labels.OuterFaces (.join cut l h apart) E.e)

theorem makeEnds : Nonempty (H.Ends J F) := by
  obtain ⟨a,ha⟩ := H.shortExists
  obtain ⟨b,c,sb,sc,bb,bc,lb,lc⟩ := H.faceSpeeds
  obtain ⟨R₀,er,ar⟩ := H.startProduct
  obtain ⟨S,es,as'⟩ := H.finishProduct
  have inc : E.e ∘ C.incoming.map = (E.restrict cut.left).e ∘ L.incoming.map :=
    congrArg (fun a => E.e ∘ a) cut.base.symm
  have out : E.e ∘ C.outgoing.map = (E.restrict cut.right).e ∘ R.outgoing.map :=
    congrArg (fun a => E.e ∘ a) cut.top.symm
  have li : IsEmbedding (E.e ∘ C.incoming.map) := inc.symm ▸ D.incoming
  have hi : IsEmbedding (E.e ∘ C.outgoing.map) := out.symm ▸ G.outgoing
  have lp : ∀ x, matchesAt (charts A.smooth) (tests (patches W.smooth.smoothStructure.val))
      (E.e ∘ C.incoming.map) x := by rw [inc]; exact D.marked.2.2.2.2.1
  have hp : ∀ x, matchesAt (charts B.smooth) (tests (patches W.smooth.smoothStructure.val))
      (E.e ∘ C.outgoing.map) x := by rw [out]; exact G.marked.2.2.2.2.2.1
  obtain ⟨P,p,rp⟩ := EndCollar.adjusted li lp er sb bb ha.pos H.up.pos ha.weight
  obtain ⟨Q,q,sq⟩ := EndCollar.adjusted hi hp es sc bc ha.pos H.up.pos ha.weight
  refine ⟨⟨P,Q,p,q,a,ha.pos,ha.small,?_⟩⟩
  intro x hx t
  obtain ⟨y,z,⟨r⟩⟩ := H.regularLine J F x hx
  obtain ⟨u,i,eu,ei,ep⟩ := rp x t
  obtain ⟨v,j,ev,ej,eq⟩ := sq z t
  rw [lb x y r.xy] at eu
  rw [lc y z r.yz] at ev
  have base := H.cylinderBase J x
  have top := H.cylinderLines J x y z r.xy r.yz
  refine ⟨⟨i,ei.trans base.symm,?_⟩,⟨j,ej.trans top.symm,?_⟩⟩
  · intro w ew
    obtain ⟨m,em,k⟩ := ar r.d r.firstOut u
    have h := em.trans (H.leftBase r.left)
    let u' : I := ⟨H.down.scale*u.val,mul_nonneg H.down.pos.le u.property.1,
      (mul_le_of_le_one_right H.down.pos.le u.property.2).trans (by linarith [H.down.small])⟩
    refine (ep m h).trans ((k u' rfl).trans (r.matchStart J ha w u' ?_ ?_ ?_).symm)
    · rw [ew]; exact mul_le_of_le_one_right ha.pos.le t.property.2
    · change H.down.scale*u.val = _
      rw [ew,eu,ratio]
      have := H.down.pos
      have := H.up.pos
      field_simp
      <;> ring
    · exact mul_le_of_le_one_right H.down.pos.le u.property.2
  · intro w ew
    obtain ⟨m,em,k⟩ := as' r.e r.secondOut v
    have h : m.val = E.e (C.outgoing.map z) := by
      refine em.trans ((congrArg (Relocate.move _ H.second) r.right).trans ?_)
      rw [Relocate.onBody]
      exact (H.rightFix _ (.inl (mem_range_self z))).trans (congrArg E.e (congrFun cut.top z))
    let v' : I := ⟨1-H.up.scale*v.val,by nlinarith [H.up.small,H.up.pos,v.property.2],
      sub_le_self _ (mul_nonneg H.up.pos.le v.property.1)⟩
    have vt : 1-v'.val = H.up.scale*v.val := sub_sub_cancel _ _
    refine (eq m h).trans ((k v' rfl).trans ?_)
    have e : (unitInterval.symm w).val = a*t.val := by
      change 1-w.val = _
      rw [ew,sub_sub_cancel]
    have hw : (unitInterval.symm w).val ≤ a := e.le.trans
      (mul_le_of_le_one_right ha.pos.le t.property.2)
    have eq' : 1-v'.val = H.speed y*(unitInterval.symm w).val := by
      rw [vt,e,ev]
      have := H.up.pos
      field_simp
      <;> ring
    have fin := r.matchFinish J ha _ v' hw eq'
      (vt.le.trans (mul_le_of_le_one_right H.up.pos.le v.property.2))
    rw [unitInterval.symm_symm] at fin
    exact fin.symm
end Absorption.Pair

theorem joinedCylinder (cut : Cut L R C) (l : Batch k q L r f) (h : Batch k q R s g)
    (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z))
    (hl : BatchModel l) (hr : BatchModel h)
    (E : Place (patches W.smooth.smoothStructure.val) C)
    {O : Set A.X} (op : IsOpen O)
    (big : {x | ¬ ∃ z y, f x y ∧ g y z} ⊆ O)
    (F : Labels.OuterFaces (.join cut l h apart) E.e) :
    ∃ (U : Set A.X) (V : Set M.X)
      (D : Child W l (E.restrict cut.left) U)
      (G : Child W h (E.restrict cut.right) V)
    (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q (r+s))
    (P : LocalRounding T) (u : A.X ≃ T.N.X),
    T.region = range E.e ∧
    (∀ x, T.cyl (u x,0) = E.e (C.incoming.map x)) ∧
    (∀ i w, T.foot i w = u ((F.lower i).a w)) ∧
    (∀ i w, T.disk i (SurgeryData.free w) = E.e (C.outgoing.map ((F.upper i).a w))) ∧
    (∀ x y z, f x y → g y z → T.cyl (u x,1) = E.e (C.outgoing.map z)) ∧
    (∀ i, closure (P.tube i) ⊆ u '' O) ∧
    (∀ i : Fin r, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → D.T.disk i w = T.disk (i.castAdd s) w) ∧
    (∀ i : Fin s, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → G.T.disk i w = T.disk (i.natAdd r) w)
  := by
  obtain ⟨U,V,D,G,ou,ov,cu,bu,bv,pull,sep,away,rest⟩ := prepare cut l h apart hl hr E op big
  obtain ⟨H⟩ := Absorption.both D G away bv
  obtain ⟨J⟩ := H.band
  obtain ⟨ends⟩ := H.makeEnds J F
  refine ⟨U,V,D,G,H.joinedTrace J F,H.rounding J F ends,Equiv.refl A.X,
    H.joinedRegion J F,H.cylinderBase J,fun _ _ => rfl,H.free F,H.cylinderLines J,?_,
    H.earlier,H.later⟩
  intro i x hx
  exact ⟨x,H.supported J F cu pull sep i hx,rfl⟩

theorem joinedCylinderResult : joinedCylinderSpec := by
  intro d k q A M B L R C r s f g W cut l h apart hl hr E O op big F
  exact ⟨E.restrict cut.left,E.restrict cut.right,rfl,rfl,
    joinedCylinder cut l h apart hl hr E op big F⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
