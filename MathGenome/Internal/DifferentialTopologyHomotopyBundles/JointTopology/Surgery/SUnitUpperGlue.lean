import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SUnitUpperGlue
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.SUnitUpperGlue
open HandleData SurgeryData Set Topology
open Surgery.TraceCharts Surgery.ModelTrace
variable {L N M : Closed.{0} 2}

/-- Keep the two smooth inclusions in the concatenation and the quotient
map. These are needed to transport the upper handle presentation. -/
structure Splice (C : Cobordism L N) (D : Cobordism N M) where
  result : Cobordism L M
  left : C.W.X → result.W.X
  right : D.W.X → result.W.X
  leftEmb : IsSmoothEmbedding C.W.smooth result.W.smooth left
  rightEmb : IsSmoothEmbedding D.W.smooth result.W.smooth right
  leftPlots : ∀ x, matchesAt (charts C.W.smooth) (charts result.W.smooth) left x
  rightPlots : ∀ x, matchesAt (charts D.W.smooth) (charts result.W.smooth) right x
  incoming : result.incoming.map = left ∘ C.incoming.map
  outgoing : result.outgoing.map = right ∘ D.outgoing.map
  meet : ∀ x y, left x = right y ↔ ∃ a, C.outgoing.map a = x ∧ D.incoming.map a = y
  quotient : IsQuotientMap (Sum.elim left right)

structure Seam (C : Cobordism L N) (D : Cobordism N M) (J : Splice C D)
    (l : Collar N.smooth C.W C.outgoing.map) (r : Collar N.smooth D.W D.incoming.map) where
  j : N.X × Ioo (-l.width) r.width → J.result.W.X
  product : openProduct (pair (charts N.smooth) (ambient Subtype.val)) (charts J.result.W.smooth) j
  minus : ∀ z (h : z.2.val ≤ 0), j z =
    J.left (l.j (z.1, ⟨-z.2.val, neg_nonneg.mpr h, by simpa using neg_lt_neg z.2.property.1⟩))
  plus : ∀ z (h : 0 ≤ z.2.val), j z =
    J.right (r.j (z.1, ⟨z.2.val, h, z.2.property.2⟩))

theorem splice (C : Cobordism L N) (D : Cobordism N M)
    (l : Collar N.smooth C.W C.outgoing.map) (r : Collar N.smooth D.W D.incoming.map) :
    ∃ J : Splice C D, Nonempty (Seam C D J l r) := by
  let I : GlueData.Input 2 := ⟨C.W,D.W,C.compact,D.compact,N,N,C.outgoing,D.incoming,
    l,r,id,Surgery.CollarLift.identity N.toBody⟩
  obtain ⟨Q⟩ := DGlue.topology I
  obtain ⟨S,_,bd,left,right,patch⟩ := DGlue.gluedAtlas Q
  have le := DGlue.embeddingOfMatches Q.left (DGlue.smoothOfMatches Q.left.continuous left) left
  have re := DGlue.embeddingOfMatches Q.right (DGlue.smoothOfMatches Q.right.continuous right) right
  let W : Body 3 := ⟨Q.Y,.halfSpace,S⟩
  have bd' : boundary S = range (Q.i ∘ C.incoming.map) ∪ range (Q.j ∘ D.outgoing.map) := by
    rw [bd,range_comp,range_comp]
    unfold DGlue.unused
    exact congrArg₂ (· ∪ ·) (congrArg (Q.i '' ·) (C3_1.unused C))
      (congrArg (Q.j '' ·) (C3_1.unused (C3_1.swap D)))
  have sep : ∀ x y, Q.i (C.incoming.map x) ≠ Q.j (D.outgoing.map y) := by
    intro x y e
    obtain ⟨a,ha,_⟩ := (Q.meet _ _).mp e
    exact ((C3_1.unused C).symm ▸ (mem_range_self x : C.incoming.map x ∈ range C.incoming.map) :
      C.incoming.map x ∈ boundary C.W.smooth \ range C.outgoing.map).2 ⟨a,ha⟩
  obtain ⟨F,G,hF,hG,hd,hc⟩ := C3_1.makeEnds W _ _
    ((C3_1.faceParam C.incoming).comp (C3_1.paramEmb le))
    ((C3_1.faceParam D.outgoing).comp (C3_1.paramEmb re)) sep bd'
  exact ⟨⟨⟨W,Q.compact,F,G,hd,hc⟩,Q.i,Q.j,le,re,left,right,hF,hG,Q.meet,Q.quotient⟩,⟨⟨Q.seam,patch,Q.minus,Q.plus⟩⟩⟩

variable {C : Cobordism L N} {D : Cobordism N M}

theorem Splice.connected (Q : Splice C D) [Nonempty N.X]
    (h : ConnectedSpace C.W.X) (k : ConnectedSpace D.W.X) :
    ConnectedSpace Q.result.W.X := by
  have cov : range Q.left ∪ range Q.right = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨u,rfl⟩ := Q.quotient.surjective y
    cases u with
    | inl x => exact Or.inl ⟨x,rfl⟩
    | inr x => exact Or.inr ⟨x,rfl⟩
  rw [connectedSpace_iff_univ,← cov]
  obtain ⟨z⟩ := (inferInstance : Nonempty N.X)
  refine IsConnected.union ⟨Q.left (C.outgoing.map z),⟨_,rfl⟩,D.incoming.map z,
    ((Q.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩ ?_ ?_
  · exact isConnected_range (continuous_iff_continuousAt.mpr fun x => (Q.leftEmb.1 x).1)
  · exact isConnected_range (continuous_iff_continuousAt.mpr fun x => (Q.rightEmb.1 x).1)


lemma cylinderStart {k q : ℕ} {a : Framing L k q} (T : Trace a C) :
    ∃ F : Face T.cylinder L, (∀ x, F.map x = T.parametrization (x,0)) ∧
      Disjoint (range F.incl) (range T.top.incl) ∧ range F.incl ∪ range T.top.incl = univ := by
  let R : L.X × unitInterval ≃ₜ L.X × unitInterval :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  have hr : initialProduct L T.cylinder (T.parametrization ∘ R) := by
    refine ⟨⟨T.product.1.1.comp R.isOpenEmbedding,?_⟩,T.product.2.comp R.surjective⟩
    intro _ n s g x _
    refine Iff.trans ?_ (T.product.1.2 _ n s (R ∘ g) x rfl)
    exact and_congr Iff.rfl (goodOneSub (f := fun y => (g y).2.val)).symm
  obtain ⟨F,hF⟩ := productTop hr
  have base (x) : F.map x = T.parametrization (x,0) := by
    rw [hF]
    change T.parametrization (x,unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
  refine ⟨F,base,?_,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    have e : F.map x = T.top.map y := congrArg Subtype.val h.symm
    rw [base,T.level] at e
    exact zero_ne_one (congrArg Prod.snd (T.product.1.1.injective e))
  · obtain ⟨P⟩ := productCylinder L
    have bd := cylinderBoundary T.product P.S (fun _ => P.product) P.bd
    apply eq_univ_of_forall
    rintro ⟨y,hy⟩
    rw [bd] at hy
    rcases hy with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact Or.inl ⟨x,Subtype.ext (base x)⟩
    · exact Or.inr ⟨x,Subtype.ext (T.level x)⟩

noncomputable def cylinderCob {k q : ℕ} {a : Framing L k q} (T : Trace a C) :
    Cobordism L L where
  W := T.cylinder
  compact := by
    have := L.closed.1
    exact T.product.2.compactSpace T.product.1.1.continuous
  incoming := (cylinderStart T).choose
  outgoing := T.top
  separate := (cylinderStart T).choose_spec.2.1
  cover := (cylinderStart T).choose_spec.2.2

noncomputable def startProduct {k q : ℕ} {a : Framing L k q} (T : Trace a C) :
    Cylinder (cylinderCob T) where
  j := T.parametrization
  product := T.product
  base x := ((cylinderStart T).choose_spec.1 x).symm
  top := congrArg range (funext T.level).symm

variable {b : Framing N 2 1} (U : Trace b D)
  (J : Splice C (cylinderCob U))

noncomputable def cylinderLayer : Layer C.W J.result.W N where
  old := J.left
  foot := C.outgoing.incl
  clopen := C.outgoing.components
  footEmb := by
    have := N.closed.1
    exact (C3_1.faceParam C.outgoing).embedding
  oldEmb := J.leftEmb
  strip := J.right ∘ U.parametrization
  stripEmb := by
    obtain ⟨e,he⟩ := J.rightEmb.2.2.2
    have hj : IsEmbedding J.right := by
      rw [show J.right = Subtype.val ∘ e from (funext he).symm]
      exact IsEmbedding.subtypeVal.comp e.isEmbedding
    exact hj.comp U.product.1.1.isEmbedding
  product := fun _ n s f x _ => (U.product.1.2 _ n s f x rfl).trans
    (J.rightPlots _ n s (U.parametrization ∘ f) x rfl)
  bottom x := ((J.meet _ _).mpr ⟨x,rfl,(cylinderStart U).choose_spec.1 x⟩).symm
  meet := by
    rintro ⟨z,t⟩
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨x,_,e⟩ := (J.meet _ _).mp h
      exact congrArg Prod.snd (U.product.1.1.injective
        (e.symm.trans ((cylinderStart U).choose_spec.1 x)))
    · rintro rfl
      exact ⟨_,(J.meet _ _).mpr ⟨z,rfl,(cylinderStart U).choose_spec.1 z⟩⟩
  cover := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p,rfl⟩ := J.quotient.surjective x
    cases p with
    | inl y => exact Or.inr ⟨y,rfl⟩
    | inr y =>
      obtain ⟨z,rfl⟩ := U.product.2 y
      exact Or.inl ⟨z,rfl⟩
  top := by
    rintro ⟨z,t⟩
    constructor
    · intro h
      let x : boundary J.result.W.smooth := ⟨_,h⟩
      have m : x ∈ range J.result.incoming.incl ∪ range J.result.outgoing.incl :=
        J.result.cover.symm ▸ mem_univ _
      rcases m with ⟨u,e⟩|⟨u,e⟩
      · have he : J.result.incoming.map u = J.right (U.parametrization (z,t)) :=
          congrArg Subtype.val e
        rw [J.incoming] at he
        obtain ⟨v,hv,_⟩ := (J.meet _ _).mp he
        exact (disjoint_left.mp C.separate (mem_range_self u) ⟨v,Subtype.ext hv⟩).elim
      · have he : J.result.outgoing.map u = J.right (U.parametrization (z,t)) :=
          congrArg Subtype.val e
        rw [J.outgoing] at he
        exact congrArg Prod.snd (U.product.1.1.injective
          ((J.rightEmb.2.1 he).symm.trans (U.level u)))
    · rintro rfl
      change J.right (U.parametrization (z,1)) ∈ _
      rw [← U.level]
      have hz : J.result.outgoing.map z ∈ boundary J.result.W.smooth := (J.result.outgoing.incl z).property
      rw [J.outgoing] at hz
      exact hz

noncomputable def addCylinder : Extension C.outgoing J.result.outgoing J.left :=
  .strip _ (cylinderLayer U J) (fun _ => rfl) (fun x => by
    rw [J.outgoing]
    exact congrArg J.right (U.level x).symm)

lemma Splice.embedRight (Q : Splice C D) : IsEmbedding Q.right := by
  obtain ⟨e,he⟩ := Q.rightEmb.2.2.2
  rw [show Q.right = Subtype.val ∘ e from (funext he).symm]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

variable (Q : Splice C D)

/-- The whole-body splice contains the partial splice as a closed subspace. -/
lemma partialInclusion :
    ∃ i : J.result.W.X → Q.result.W.X, IsEmbedding i ∧
      (∀ x, i (J.left x) = Q.left x) ∧
      ∀ y, i (J.right y) = Q.right (U.step.glue.old y) := by
  classical
  let f : C.W.X ⊕ (cylinderCob U).W.X → Q.result.W.X :=
    Sum.elim Q.left (Q.right ∘ U.step.glue.old)
  let r := Sum.elim J.left J.right
  have cross (x y) : Q.left x = Q.right (U.step.glue.old y) ↔ J.left x = J.right y := by
    rw [Q.meet,J.meet]
    apply exists_congr
    intro z
    have e : D.incoming.map z = U.step.glue.old ((cylinderCob U).incoming.map z) :=
      (U.bottom z).symm.trans (congrArg U.step.glue.old ((cylinderStart U).choose_spec.1 z).symm)
    rw [e,U.step.glue.oldEmb.injective.eq_iff]
  have ker (x y) : f x = f y ↔ r x = r y := by
    cases x <;> cases y
    · exact Q.leftEmb.2.1.eq_iff.trans J.leftEmb.2.1.eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross _ _).trans eq_comm)
    · exact (Q.rightEmb.2.1.comp U.step.glue.oldEmb.injective).eq_iff.trans
        J.rightEmb.2.1.eq_iff.symm
  choose s hs using J.quotient.surjective
  let i := f ∘ s
  have eq (x) : i (r x) = f x := (ker _ _).mpr (hs _)
  have cont : Continuous i := by
    apply J.quotient.continuous_iff.mpr
    rw [show i ∘ Sum.elim J.left J.right = f from funext eq]
    exact (continuous_iff_continuousAt.mpr fun x => (Q.leftEmb.1 x).1).sumElim
      (Q.embedRight.continuous.comp U.step.glue.oldEmb.continuous)
  have := J.result.compact
  have := Q.result.W.smooth.topologicalManifold.hausdorff
  refine ⟨i,(cont.isClosedEmbedding ?_).isEmbedding,fun x => eq (.inl x),fun y => eq (.inr y)⟩
  intro x y h
  exact (hs x).symm.trans (((ker _ _).mp h).trans (hs y))

theorem upperPushout :
    ∃ P : Pushout J.result.W Q.result.W (J.result.outgoing.map ∘ b.a),
      (∀ x, P.old (J.left x) = Q.left x) ∧
      (∀ y, P.old (J.right y) = Q.right (U.step.glue.old y)) ∧
      P.block = Q.right ∘ U.step.glue.block := by
  obtain ⟨i,hi,left,right⟩ := partialInclusion U J Q
  let block := Q.right ∘ U.step.glue.block
  have hb : IsEmbedding block := Q.embedRight.comp U.step.glue.blockEmb
  refine ⟨⟨i,block,hi,hb,?_,?_⟩,left,right,rfl⟩
  · intro x p
    constructor
    · intro h
      obtain ⟨u,rfl⟩ := J.quotient.surjective x
      cases u with
      | inl y =>
        change i (J.left y) = Q.right (U.step.glue.block p) at h
        rw [left] at h
        obtain ⟨v,_,hv⟩ := (Q.meet _ _).mp h
        obtain ⟨z,hz,_⟩ := (U.step.glue.meet _ _).mp ((U.bottom v).trans hv)
        change U.top.map (b.a z) = _ at hz
        rw [U.level] at hz
        exact (one_ne_zero (congrArg Prod.snd (U.product.1.1.injective hz))).elim
      | inr y =>
        change i (J.right y) = Q.right (U.step.glue.block p) at h
        rw [right] at h
        obtain ⟨z,hz,hw⟩ := (U.step.glue.meet _ _).mp (Q.rightEmb.2.1 h)
        exact ⟨z,(congrFun J.outgoing _).trans (congrArg J.right hz),hw⟩
    · rintro ⟨z,rfl,rfl⟩
      rw [Function.comp_apply,J.outgoing,Function.comp_apply,right]
      exact congrArg Q.right ((U.step.glue.meet _ _).mpr ⟨z,rfl,rfl⟩)
  · have := J.result.compact
    have := Q.result.W.smooth.topologicalManifold.hausdorff
    have compactDisk (k : ℕ) : CompactSpace (Disk k) :=
      isCompact_iff_compactSpace.mp (by
        simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) 1)
    have := compactDisk 1
    have := compactDisk 2
    apply IsQuotientMap.of_surjective_continuous _ (hi.continuous.sumElim hb.continuous)
    intro z
    obtain ⟨u,rfl⟩ := Q.quotient.surjective z
    cases u with
    | inl x => exact ⟨.inl (J.left x),left x⟩
    | inr y =>
      obtain ⟨p,rfl⟩ := U.step.glue.quotientMap.surjective y
      cases p with
      | inl x => exact ⟨.inl (J.right x),right x⟩
      | inr x => exact ⟨.inr x,rfl⟩

end JointTopology.SUnitUpperGlue

namespace JointTopology.SUnitUpperGlue
open HandleData SurgeryData Set
variable {L N M : Closed.{0} 2} {C : Cobordism L N} {D : Cobordism N M}
    {b : Framing N 2 1} (U : Trace b D)
    (J : Splice C (cylinderCob U)) (Q : Splice C D)

/-- The smooth data still needed on the pushout from upperPushout. -/
structure UpperAttachment where
  A : Attachment J.result.W Q.result.W (J.result.outgoing.map ∘ b.a)
  left : ∀ x, A.old (J.left x) = Q.left x
  right : ∀ y, A.old (J.right y) = Q.right (U.step.glue.old y)
  block : A.block = Q.right ∘ U.step.glue.block

variable {U J Q} (A : UpperAttachment U J Q)

def UpperAttachment.step : Step J.result.outgoing Q.result.outgoing b where
  glue := A.A
  endMap := U.step.endMap
  oldEnd x := by
    rw [Q.outgoing,congrFun J.outgoing x.val,Function.comp_apply,Function.comp_apply,A.right]
    exact congrArg Q.right (U.step.oldEnd x)
  newEnd p := by
    rw [Q.outgoing,A.block]
    exact congrArg Q.right (U.step.newEnd p)

open Topology Filter

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {i : X → Z} {j : Y → Z}

lemma openLeft (q : IsQuotientMap (Sum.elim i j)) (e : Function.Injective i)
    {V : Set X} (o : IsOpen V) (away : ∀ x ∈ V, ∀ y, i x ≠ j y) : IsOpen (i '' V) := by
  rw [← q.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (i ⁻¹' (i '' V)) ∧ IsOpen (j ⁻¹' (i '' V))
  rw [preimage_image_eq _ e,show j ⁻¹' (i '' V) = ∅ from
    eq_empty_of_forall_notMem fun y ⟨x,hx,h⟩ => away x hx y h]
  exact ⟨o,isOpen_empty⟩

lemma openRight (q : IsQuotientMap (Sum.elim i j)) (e : Function.Injective j)
    {V : Set Y} (o : IsOpen V) (away : ∀ y ∈ V, ∀ x, i x ≠ j y) : IsOpen (j '' V) := by
  rw [← q.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (i ⁻¹' (j '' V)) ∧ IsOpen (j ⁻¹' (j '' V))
  rw [preimage_image_eq _ e,show i ⁻¹' (j '' V) = ∅ from
    eq_empty_of_forall_notMem fun x ⟨y,hy,h⟩ => away y hy x h.symm]
  exact ⟨isOpen_empty,o⟩

lemma Splice.post {V : Plots X} {f : X → D.W.X} (Q : Splice C D)
    (p : openProduct V (charts D.W.smooth) f)
    (h : ∀ x, f x ∉ range D.incoming.map) :
    openProduct V (charts Q.result.W.smooth) (Q.right ∘ f) := by
  refine ⟨⟨Q.embedRight.comp p.1.isEmbedding,?_⟩,fun z n s g x hx =>
    (p.2 z n s g x hx).trans (Q.rightPlots _ n s (f ∘ g) x rfl)⟩
  rw [range_comp]
  apply openRight Q.quotient Q.rightEmb.2.1 p.1.isOpen_range
  rintro _ ⟨x,rfl⟩ y e
  obtain ⟨z,_,hz⟩ := (Q.meet _ _).mp e
  exact h x ⟨z,hz⟩

omit [TopologicalSpace X] in
/-- Test the germ of an embedding using plots lifted to a neighborhood of the point. -/
lemma viaPatch {W B : Body.{0} 3} {f : X → W.X} {g : W.X → B.X} {z : X}
    (o : range f ∈ 𝓝 (f z)) (hg : IsEmbedding g)
    (test : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (u : s → X) (t : s), u t = z →
      (charts W.smooth s (f ∘ u) t ↔ charts B.smooth s (g ∘ f ∘ u) t))
    (hf : Function.Injective f) :
    matchesAt (charts W.smooth) (charts B.smooth) g (f z) := by
  classical
  intro n s v t ht
  let : Nonempty X := ⟨z⟩
  let u := Function.invFun f ∘ v
  have e (c : ContinuousAt v t) : f ∘ u =ᶠ[𝓝 t] v := by
    filter_upwards [c.eventually (show range f ∈ 𝓝 (v t) by rw [ht]; exact o)] with y hy
    exact Function.invFun_eq hy
  have eq (c : ContinuousAt v t) :
      charts W.smooth s v t ↔ charts B.smooth s (g ∘ v) t :=
    (DGlue.chartsCongr _ (e c)).symm.trans ((test n s u t
      (hf ((e c).eq_of_nhds.trans ht))).trans (DGlue.chartsCongr _ ((e c).fun_comp g)))
  exact ⟨fun h => (eq h.1).mp h,fun h =>
    (eq (hg.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

end

lemma leftOpenAt (J : Splice C D) (x : C.W.X) (h : x ∉ range C.outgoing.map) :
    range J.left ∈ 𝓝 (J.left x) := by
  have := N.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  have o := (isCompact_range (continuous_iff_continuousAt.mpr fun y =>
    ((C3_1.faceParam C.outgoing).sm y).1)).isClosed.isOpen_compl
  refine mem_of_superset ((openLeft J.quotient J.leftEmb.2.1 o ?_).mem_nhds
    ⟨x,h,rfl⟩) (image_subset_range _ _)
  intro u hu v e
  obtain ⟨z,hz,_⟩ := (J.meet _ _).mp e
  exact hu ⟨z,hz⟩

lemma rightOpenAt (J : Splice C D) (x : D.W.X) (h : x ∉ range D.incoming.map) :
    range J.right ∈ 𝓝 (J.right x) := by
  have := N.closed.1
  have := D.W.smooth.topologicalManifold.hausdorff
  have o := (isCompact_range (continuous_iff_continuousAt.mpr fun y =>
    ((C3_1.faceParam D.incoming).sm y).1)).isClosed.isOpen_compl
  refine mem_of_superset ((openRight J.quotient J.rightEmb.2.1 o ?_).mem_nhds
    ⟨x,h,rfl⟩) (image_subset_range _ _)
  intro u hu v e
  obtain ⟨z,_,hz⟩ := (J.meet _ _).mp e
  exact hu ⟨z,hz⟩
open Surgery Surgery.TraceCharts

/-- A signed patch contained in the complement of the bottom. -/
def CleanPatch {X Y : Body.{0} 3} {a : Wall 2 1 → X.X}
    (P : Pushout X Y a) (B : Set Y.X) (z : Wall 2 1) : Prop :=
  ∃ (V : Set (Wall 2 1)) (r : ℝ), IsOpen V ∧ z ∈ V ∧ 0 < r ∧
    V ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (j : Band V r → Y.X)
      (l : V × Half r → X.X) (h : V × Half r → Handle 2 1),
      (∀ p, j p ∉ B) ∧
      openProduct (bandPlots V r) (charts Y.smooth) j ∧
      openProduct (halfPlots V r) (charts X.smooth) l ∧
      openProduct (halfPlots V r) (handlePlots 2 1) h ∧
      (∀ p, p.2.val = 0 → l p = a p.1.val ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → j (p.1,t) = P.old (l p) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = P.block (h p)

structure Clean {X Y : Body.{0} 3} {a : Wall 2 1 → X.X}
    (H : Attachment X Y a) (B : Set Y.X) : Prop where
  away : ∀ p, H.rounding.chart p ∉ B
  patch : ∀ z, H.old (a z) ∉ H.rounding.zone → CleanPatch H.toPushout B z

section PreparedTrace
open C3_1
variable {P : Joined (topFoot b)} {R : Prepared P} (A₀ : Prepared.Atlas R)
    (W : ProductCylinder N)

lemma cleanAttach : Clean (A₀.attach W) (range P.bottom) := by
  constructor
  · intro p h
    exact disjoint_left.mp R.toCorner.bottom_away h ⟨(p.1,R.change.symm p.2),rfl⟩
  intro z hz
  have ht := insideSub (k := 2) (q := 1) (half_pos R.spos)
  have ho := insideOpen (k := 2) (q := 1) (R.s/2)
  refine ⟨_,R.r,ho,not_not.mp (fun h => hz (R.zone_foot z h)),R.pos,ht,
    R.band,cylinderBand b R.small,diskBand R.small,?_,⟨R.bandOpen,A₀.bandPlot⟩,
    W.transfer (cylinderBandProduct b R.small ho ht),diskBandProduct R.small ho,
    bandBase b R.small,?_⟩
  · rintro ⟨x,t⟩ ⟨v,h⟩
    rcases le_total 0 t.val with he|he
    · let u : Half R.r := ⟨t.val,he,t.property.2⟩
      have e := P.left.injective (h.trans (R.plusEq (x,u)))
      have e' : (0 : ℝ) = 1 - t.val := congrArg (fun y : N.X × unitInterval => y.2.val) e
      linarith [t.property.2,R.small]
    · let u : Half R.r := ⟨-t.val,neg_nonneg.mpr he,by simpa using neg_lt_neg t.property.1⟩
      rw [show t = minus u from Subtype.ext (neg_neg _).symm] at h
      obtain ⟨w,hw,_⟩ := (P.meet _ _).mp (h.trans (R.minusEq (x,u)))
      exact one_ne_zero (congrArg Prod.snd hw)
  · intro p t ht
    refine ⟨?_,?_⟩
    · rw [show t = plus p.2 from Subtype.ext ht.symm]
      exact R.plusEq p
    · intro s hs
      rw [show s = minus p.2 from Subtype.ext (hs.trans (congrArg Neg.neg ht.symm))]
      exact R.minusEq p

def startTime {w : ℝ} (h : w < 1) (p : N.X × Half w) : N.X × unitInterval :=
  (p.1,⟨p.2.val,p.2.property.1,(p.2.property.2.trans h).le⟩)

lemma startOpen {w : ℝ} (h : w < 1) : IsOpenEmbedding (startTime (N := N) h) := by
  have eq : startTime (N := N) h =
      Prod.map id (unitInterval.symmHomeomorph ∘ height h) := by
    funext p
    exact Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _).symm)
  rw [eq]
  exact IsOpenEmbedding.id.prodMap (unitInterval.symmHomeomorph.isOpenEmbedding.comp (heightOpen h))

lemma startSafe (R : Prepared P) (x : N.X × unitInterval) (hx : x.2.val < 1 - R.r) :
    P.old x ∉ R.zone ∧ x ∉ range (topFoot b) := by
  have no : x ∉ range (topFoot b) := by
    rintro ⟨z,rfl⟩
    change (1:ℝ) < 1 - R.r at hx
    linarith [R.pos]
  refine ⟨fun h => ?_,no⟩
  obtain ⟨p,hp⟩ := R.zone_sub h
  rcases splitAngle p with ⟨y,rfl⟩|⟨y,rfl⟩
  · have e := P.left.injective ((R.old y).symm.trans hp)
    have he : 1 - y.2.val.1 = x.2.val := congrArg (fun w : N.X × unitInterval => w.2.val) e
    linarith [(abs_lt.mp y.2.property.1.1).2]
  · obtain ⟨z,hz,_⟩ := (P.meet _ _).mp (hp.symm.trans (R.block y))
    exact no ⟨z,hz⟩

lemma preparedGlue (j : N.X → N.X × unitInterval) (hj : j = Time.slice 1) :
    ∃ H : Attachment (Time.bulkBody W.S) A₀.body (j ∘ b.a),
      H.old = P.old ∧ H.block = P.block ∧ Clean H (range P.bottom) := by
  subst j
  exact ⟨A₀.attach W,rfl,rfl,cleanAttach A₀ W⟩

end PreparedTrace

/-- A single strip parametrizes both right collars. The full trace uses its
image under the old summand of the attachment. -/
structure Link (U : Trace b D) where
  width : ℝ
  pos : 0 < width
  j : N.X × Half width → U.cylinder.X
  base : ∀ x, j (x,⟨0,le_rfl,pos⟩) = (cylinderCob U).incoming.map x
  inward : ∀ p, j p ∈ boundary U.cylinder.smooth ↔ p.2.val = 0
  product : openProduct (pair (charts N.smooth) (ambient Subtype.val)) (charts U.cylinder.smooth) j
  inward' : ∀ p, U.step.glue.old (j p) ∈ boundary D.W.smooth ↔ p.2.val = 0
  product' : openProduct (pair (charts N.smooth) (ambient Subtype.val))
    (charts D.W.smooth) (U.step.glue.old ∘ j)

def Link.front (K : Link U) : Collar N.smooth (cylinderCob U).W (cylinderCob U).incoming.map :=
  ⟨K.width,K.pos,K.j,K.base,K.inward,K.product⟩

def Link.back (K : Link U) : Collar N.smooth D.W D.incoming.map :=
  ⟨K.width,K.pos,_,fun x => (congrArg U.step.glue.old ((K.base x).trans
    ((cylinderStart U).choose_spec.1 x))).trans (U.bottom x),K.inward',K.product'⟩

/-- The chart radius is less than one. Use the initial strip of width one
minus this radius, where the rounding chart cannot meet the cylinder. -/
theorem cleanTrace (b : Framing N 2 1) :
    ∃ (M : Closed.{0} 2) (D : Cobordism N M) (U : Trace b D),
      Clean U.step.glue (range D.incoming.map) ∧ Nonempty (Link U) := by
  obtain ⟨P⟩ := topologicalTrace b
  obtain ⟨R⟩ := prepare P
  obtain ⟨A₀⟩ := R.atlas
  obtain ⟨W⟩ := productCylinder N
  obtain ⟨E⟩ := A₀.ends
  obtain ⟨H,h₁,h₂,h₃⟩ := preparedGlue A₀ W W.top.map W.level
  obtain ⟨J₀⟩ := E.collars
  have hk (x : complement b) : E.G.map (E.replacement.keep x) = H.old (W.top.map x.val) := by
    rw [h₁,W.level]
    exact E.last (P.keep x)
  have hi (p : Wall 1 2) : E.G.map (E.replacement.insert p) = H.block (free p) := by
    rw [h₂]
    exact E.last (P.insert p)
  let step : Step W.top E.G b := ⟨H,E.replacement,hk,hi⟩
  have hb (x : N.X) : H.old (x,0) = E.F.map x := by rw [h₁,E.first]; rfl
  let T : Trace b E.cob := ⟨J₀,C3_1.Time.bulkBody W.S,id,W.initial,W.top,congrFun W.level,step,hb⟩
  refine ⟨E.M,E.cob,T,?_,?_⟩
  · change Clean H (range E.F.map)
    rw [E.first]
    exact h₃
  have h : 1 - R.r < 1 := sub_lt_self _ R.pos
  let j := startTime (N := N) h
  have o : IsOpenEmbedding j := startOpen h
  have safe (p) := startSafe R (j p) p.2.property.2
  have ne (p) : (j p).2 ≠ 1 := fun e =>
    ((p.2.property.2.trans h).ne (congrArg Subtype.val e))
  refine ⟨⟨1-R.r,sub_pos.mpr R.small,j,fun x => ((cylinderStart T).choose_spec.1 x).symm,
    ?_,W.transfer ⟨o,fun _ _ _ _ _ _ => Iff.rfl⟩,?_,?_⟩⟩
  · intro p
    change j p ∈ boundary W.S ↔ _
    rw [W.bd]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · exact congrArg (fun y : N.X × unitInterval => y.2.val) hx.symm
      · exact (ne p (congrArg Prod.snd hx.symm)).elim
    · intro e
      exact .inl ⟨p.1,Prod.ext rfl (Subtype.ext e.symm)⟩
  · intro p
    change H.old (j p) ∈ boundary A₀.S ↔ _
    rw [h₁,A₀.boundary_eq,mem_union,oldEnd P]
    constructor
    · rintro (⟨x,hx⟩|⟨e,_⟩)
      · exact congrArg (fun y : N.X × unitInterval => y.2.val) (P.left.injective hx.symm)
      · exact (ne p e).elim
    · intro e
      exact .inl ⟨p.1,congrArg P.old (Prod.ext rfl (Subtype.ext e.symm))⟩
  · change openProduct _ (charts A₀.S) (H.old ∘ j)
    rw [h₁]
    refine ⟨⟨P.left.comp o.isEmbedding,?_⟩,fun z n s f x hx =>
      A₀.original _ (safe z).1 (safe z).2 n s (j ∘ f) x (congrArg j hx)⟩
    rw [range_comp]
    apply openLeft P.quotient P.left.injective o.isOpen_range
    rintro _ ⟨p,rfl⟩ y e
    obtain ⟨z,hz,_⟩ := (P.meet _ _).mp e
    exact (safe p).2 ⟨z,hz⟩

lemma notOther (C : Cobordism L N) (x : L.X) :
    C.incoming.map x ∉ range C.outgoing.map := by
  rintro ⟨z,hz⟩
  exact disjoint_left.mp C.separate (mem_range_self x) ⟨z,Subtype.ext hz⟩

lemma Splice.rightBoundary (Q : Splice C D) (x : D.W.X) (h : x ∉ range D.incoming.map) :
    Q.right x ∈ boundary Q.result.W.smooth ↔ x ∈ boundary D.W.smooth := by
  have ne : Q.right x ∉ range Q.result.incoming.map := by
    rw [Q.incoming]
    rintro ⟨u,e⟩
    obtain ⟨z,_,hz⟩ := (Q.meet _ _).mp e
    exact h ⟨z,hz⟩
  have e := C3_1.unused (C3_1.swap Q.result)
  have e' := C3_1.unused (C3_1.swap D)
  change boundary Q.result.W.smooth \ range Q.result.incoming.map = range Q.result.outgoing.map at e
  change boundary D.W.smooth \ range D.incoming.map = range D.outgoing.map at e'
  rw [Q.outgoing,range_comp,← e'] at e
  have he := Set.ext_iff.mp e (Q.right x)
  simpa only [Set.mem_sdiff,ne,not_false_eq_true,and_true,Q.rightEmb.2.1.mem_set_image,h] using he

section Transport
variable (U : Trace b D) (J : Splice C (cylinderCob U)) (Q : Splice C D)
    (P : Pushout J.result.W Q.result.W (J.result.outgoing.map ∘ b.a))
    (hl : ∀ x, P.old (J.left x) = Q.left x)
    (hr : ∀ y, P.old (J.right y) = Q.right (U.step.glue.old y))
    (hb : P.block = Q.right ∘ U.step.glue.block)
    (cl : Clean U.step.glue (range D.incoming.map))

lemma bottomEq (z : N.X) :
    U.step.glue.old ((cylinderCob U).incoming.map z) = D.incoming.map z :=
  (congrArg U.step.glue.old ((cylinderStart U).choose_spec.1 z)).trans (U.bottom z)

lemma offBottom {x : U.cylinder.X} (hx : U.step.glue.old x ∉ range D.incoming.map) :
    x ∉ range (cylinderCob U).incoming.map := by
  rintro ⟨z,rfl⟩
  exact hx ⟨z,(bottomEq U z).symm⟩

include cl in
lemma offLeft (p) : U.step.glue.rounding.left p ∉ range (cylinderCob U).incoming.map := by
  apply offBottom
  rw [U.step.glue.rounding.oldChart]
  exact cl.away _

include hr hb cl in
def liftedRound : Rounding P where
  radius := U.step.glue.rounding.radius
  support := U.step.glue.rounding.support
  pos := U.step.glue.rounding.pos
  small := U.step.glue.rounding.small
  graph := U.step.glue.rounding.graph
  smooth := U.step.glue.rounding.smooth
  domain := U.step.glue.rounding.domain
  shape := U.step.glue.rounding.shape
  change := U.step.glue.rounding.change
  fixed := U.step.glue.rounding.fixed
  chart := Q.right ∘ U.step.glue.rounding.chart
  product := Q.post U.step.glue.rounding.product cl.away
  left := J.right ∘ U.step.glue.rounding.left
  right := U.step.glue.rounding.right
  leftProduct := J.post U.step.glue.rounding.leftProduct (offLeft U cl)
  rightProduct := U.step.glue.rounding.rightProduct
  leftFace p := (J.rightBoundary _ (offLeft U cl p)).trans (U.step.glue.rounding.leftFace p)
  rightWall := U.step.glue.rounding.rightWall
  rightFree := U.step.glue.rounding.rightFree
  center := U.step.glue.rounding.center
  oldChart p := (hr _).trans (congrArg Q.right (U.step.glue.rounding.oldChart p))
  blockChart p := (congrFun hb _).trans (congrArg Q.right (U.step.glue.rounding.blockChart p))

include hr hb cl in
lemma zone (y) : Q.right y ∈ (liftedRound U J Q P hr hb cl).zone ↔
    y ∈ U.step.glue.rounding.zone := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,Q.rightEmb.2.1 e⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,rfl⟩

include hr hb cl in
lemma liftedPatch (z) (hz : P.old ((J.result.outgoing.map ∘ b.a) z) ∉
    (liftedRound U J Q P hr hb cl).zone) : signedPatch P z := by
  rw [Function.comp_apply,congrFun J.outgoing (b.a z),Function.comp_apply,hr,zone U J Q P hr hb cl] at hz
  obtain ⟨V,r,o,m,pos,sub,j,l,h,away,pj,pl,ph,base,eq⟩ := cl.patch z hz
  have off (p) : l p ∉ range (cylinderCob U).incoming.map := by
    apply offBottom
    rw [← (eq p (plus p.2) rfl).1]
    exact away _
  refine ⟨V,r,o,m,pos,sub,Q.right ∘ j,J.right ∘ l,h,Q.post pj away,J.post pl off,ph,?_,?_⟩
  · intro p e
    rw [Function.comp_apply,(base p e).1,J.outgoing]
    exact ⟨rfl,(base p e).2⟩
  · intro p t e
    exact ⟨(congrArg Q.right (eq p t e).1).trans (hr _).symm,fun s hs =>
      (congrArg Q.right ((eq p t e).2 s hs)).trans (congrFun hb _).symm⟩

variable (l : Collar N.smooth C.W C.outgoing.map) (K : Link U)
    (S : Seam C (cylinderCob U) J l K.front) (T : Seam C D Q l K.back)

include hl hr in
/-- In the two signed charts the inclusion preserves both the level and time. -/
lemma seamEq : P.old ∘ S.j = T.j := by
  funext p
  rcases le_total p.2.val 0 with h|h
  · rw [Function.comp_apply,S.minus p h,T.minus p h,hl]
  · rw [Function.comp_apply,S.plus p h,T.plus p h,hr]
    rfl

include hl hr T S in
lemma seamSmooth (z : N.X) :
    matchesAt (charts J.result.W.smooth) (charts Q.result.W.smooth) P.old
      (J.left (C.outgoing.map z)) := by
  let p : N.X × Ioo (-l.width) K.width := (z,⟨0,neg_lt_zero.mpr l.pos,K.pos⟩)
  have e : S.j p = J.left (C.outgoing.map z) := by
    rw [S.minus p le_rfl]
    apply congrArg J.left
    refine Eq.trans ?_ (l.base z)
    exact congrArg l.j (Prod.ext rfl (Subtype.ext (neg_zero : -(0:ℝ) = 0)))
  rw [← e]
  apply viaPatch (W := J.result.W) (B := Q.result.W)
    (S.product.1.isOpen_range.mem_nhds (mem_range_self p)) P.oldEmb _ S.product.1.injective
  intro n s u t ht
  rw [← Function.comp_assoc,seamEq U J Q P hl hr l K S T]
  exact (S.product.2 _ n s u t ht).symm.trans (T.product.2 _ n s u t ht)

include hl hr hb cl S T in
lemma originalSmooth (x : J.result.W.X)
    (hx : P.old x ∉ (liftedRound U J Q P hr hb cl).zone)
    (ha : x ∉ range (J.result.outgoing.map ∘ b.a)) :
    matchesAt (charts J.result.W.smooth) (charts Q.result.W.smooth) P.old x := by
  have seam (z) := seamSmooth U J Q P hl hr l K S T z
  obtain ⟨v,rfl⟩ := J.quotient.surjective x
  cases v with
  | inl y =>
    change matchesAt _ _ _ (J.left y)
    by_cases hy : y ∈ range C.outgoing.map
    · obtain ⟨z,rfl⟩ := hy
      exact seam z
    apply viaPatch (W := J.result.W) (B := Q.result.W) (leftOpenAt J y hy)
      P.oldEmb _ J.leftEmb.2.1
    intro n s u t ht
    rw [← Function.comp_assoc,show P.old ∘ J.left = Q.left from funext hl]
    exact (J.leftPlots _ n s u t ht).symm.trans (Q.leftPlots _ n s u t ht)
  | inr y =>
    change matchesAt _ _ _ (J.right y)
    by_cases hy : y ∈ range (cylinderCob U).incoming.map
    · obtain ⟨z,rfl⟩ := hy
      rw [← (J.meet _ _).mpr ⟨z,rfl,rfl⟩]
      exact seam z
    change P.old (J.right y) ∉ _ at hx
    rw [hr,zone U J Q P hr hb cl] at hx
    have no : y ∉ range (U.top.map ∘ b.a) := by
      rintro ⟨z,rfl⟩
      exact ha ⟨z,congrFun J.outgoing _⟩
    apply viaPatch (W := J.result.W) (B := Q.result.W) (rightOpenAt J y hy)
      P.oldEmb _ J.rightEmb.2.1
    intro n s u t ht
    rw [← Function.comp_assoc,show P.old ∘ J.right = Q.right ∘ U.step.glue.old from funext hr]
    exact (J.rightPlots _ n s u t ht).symm.trans
      ((U.step.glue.original y hx no n s u t ht).trans
        (Q.rightPlots _ n s (U.step.glue.old ∘ u) t rfl))

include hl hr hb cl S T in
def finish : UpperAttachment U J Q where
  left := hl
  right := hr
  block := hb
  A := {
    toPushout := P
    foot := by
      refine ⟨b.dim,?_,?_,?_⟩
      · rintro _ ⟨z,rfl⟩
        exact (J.result.outgoing.incl _).property
      · rw [J.outgoing]
        exact J.embedRight.comp U.step.glue.foot.2.2.1
      · rw [J.outgoing]
        intro z n s u t ht
        exact (U.step.glue.foot.2.2.2 z n s u t ht).trans
          (J.rightPlots _ n s ((U.top.map ∘ b.a) ∘ u) t rfl)
    rounding := liftedRound U J Q P hr hb cl
    original := originalSmooth U J Q P hl hr hb cl l K S T
    added := by
      intro p hx hp
      rw [hb,Function.comp_apply,zone U J Q P hr hb cl] at hx
      rw [hb]
      intro z s u t ht
      exact (U.step.glue.added p hx hp z s u t ht).trans
        (Q.rightPlots _ z s (U.step.glue.block ∘ u) t rfl)
    glue := liftedPatch U J Q P hr hb cl }

end Transport

lemma diskConnected (n : ℕ) : ConnectedSpace (Disk n) := by
  apply isConnected_iff_connectedSpace.mp
  simpa [Metric.closedBall] using!
    (convex_closedBall (0 : V n) 1).isConnected (by exact ⟨0, by simp⟩)

lemma attachedConnected {W Y : Body.{0} 3} (a : Wall 2 1 → W.X)
    (P : Pushout W Y a) (h : ConnectedSpace W.X) : ConnectedSpace Y.X := by
  have := diskConnected 2
  have := diskConnected 1
  let z : Wall 2 1 := (⟨!₂[1,0],by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]; norm_num⟩,⟨0,by simp⟩)
  have meet : (range P.old ∩ range P.block).Nonempty :=
    ⟨P.block (wall z),⟨a z,(P.meet _ _).mpr ⟨z,rfl,rfl⟩⟩,⟨_,rfl⟩⟩
  have cov : range P.old ∪ range P.block = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨u,rfl⟩ := P.quotientMap.surjective x
    cases u with
    | inl y => exact Or.inl ⟨y,rfl⟩
    | inr y => exact Or.inr ⟨y,rfl⟩
  rw [connectedSpace_iff_univ,← cov]
  exact (isConnected_range P.oldEmb.continuous).union meet (isConnected_range P.blockEmb.continuous)

lemma incomingOpen (Q : Splice C D) :
    ∃ V : Set C.W.X, IsOpen V ∧ range C.incoming.map ⊆ V ∧
      IsOpen (Q.left '' V) ∧ ∀ x ∈ V,
        matchesAt (charts C.W.smooth) (charts Q.result.W.smooth) Q.left x ∧
        (Q.left x ∈ boundary Q.result.W.smooth ↔ x ∈ boundary C.W.smooth) := by
  have := N.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  have o := (isCompact_range (continuous_iff_continuousAt.mpr fun y =>
    ((C3_1.faceParam C.outgoing).sm y).1)).isClosed.isOpen_compl
  refine ⟨_,o,?_,openLeft Q.quotient Q.leftEmb.2.1 o ?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact notOther C z
  · intro x hx y e
    obtain ⟨z,hz,_⟩ := (Q.meet _ _).mp e
    exact hx ⟨z,hz⟩
  intro x hx
  refine ⟨Q.leftPlots x,?_⟩
  have no : Q.left x ∉ range Q.result.outgoing.map := by
    rw [Q.outgoing]
    rintro ⟨u,e⟩
    obtain ⟨z,hz,_⟩ := (Q.meet _ _).mp e.symm
    exact hx ⟨z,hz⟩
  have e := C3_1.unused Q.result
  rw [Q.incoming,range_comp,← C3_1.unused C] at e
  have he := Set.ext_iff.mp e (Q.left x)
  change x ∉ range C.outgoing.map at hx
  simpa only [Set.mem_sdiff,no,not_false_eq_true,and_true,Q.leftEmb.2.1.mem_set_image,hx] using he

/-- Extend through a cylinder, then attach the prescribed framed handle. -/
theorem existsStep : statement := by
  intro L N C hc collars hn b
  obtain ⟨M,D,U,cl,⟨K⟩⟩ := cleanTrace b
  obtain ⟨J,⟨S⟩⟩ := splice C (cylinderCob U) collars.right K.front
  obtain ⟨Q,⟨T⟩⟩ := splice C D collars.right K.back
  obtain ⟨P,hl,hr,hb⟩ := upperPushout U J Q
  let A := finish U J Q P hl hr hb cl collars.right K S T
  have hd : ConnectedSpace D.W.X := attachedConnected _ U.step.glue.toPushout
    (U.product.2.connectedSpace U.product.1.1.continuous)
  refine ⟨J.result,J.left,⟨addCylinder U J⟩,J.incoming.symm,M,Q.result,
    Q.connected hc hd,A.step,?_,?_,?_⟩
  · rw [J.incoming,Q.incoming]
    exact funext fun x => hl _
  · obtain ⟨e,he⟩ := J.leftEmb.2.2.2
    apply P.oldEmb.comp
    rw [show J.left = Subtype.val ∘ e from (funext he).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  · change ∃ V : Set C.W.X, IsOpen V ∧ range C.incoming.map ⊆ V ∧
      IsOpen ((P.old ∘ J.left) '' V) ∧ ∀ x ∈ V,
        matchesAt (charts C.W.smooth) (charts Q.result.W.smooth) (P.old ∘ J.left) x ∧
        ((P.old ∘ J.left) x ∈ boundary Q.result.W.smooth ↔ x ∈ boundary C.W.smooth)
    rw [show P.old ∘ J.left = Q.left from funext hl]
    exact incomingOpen Q

end JointTopology.SUnitUpperGlue
