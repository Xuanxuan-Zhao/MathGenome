import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleCollars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleBlocks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData SurgeryData Set Topology Filter Surgery.TraceCharts
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {r : ℝ} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open private openWithin from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal

set_option maxHeartbeats 600000 in
theorem polarCharts (N : Body.{0} d) (comp : CompactSpace N.X)
    (a : Wall k q → N.X) (dim : k+q = d+1) (emb : IsEmbedding a)
    (sm : ∀ z, matchesAt (wallPlots k q) (charts N.smooth) a z)
    (U : Set N.X) (o : IsOpen U) (sub : range a ⊆ U) (bd : Disjoint U (boundary N.smooth)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (PolarChart N a U r) := by
  obtain ⟨J⟩ := Widen.extension N comp
  let g : Framing J.L k q := ⟨dim,J.j ∘ a,J.emb.comp emb,fun z n s f x hx =>
    (sm z n s f x hx).trans (J.smooth _ n s (a ∘ f) x rfl)⟩
  obtain ⟨R,hR,b,hb,ag,op,side⟩ := Surgery.wideFoot g
  obtain ⟨w,hw,lt⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hR))
  have l := lt.trans_le (min_le_left _ _)
  have h : 1+w < R := by linarith [lt.trans_le (min_le_right _ _)]
  let u : PolarStrip k q w → RimData.Wide k q R :=
    Prod.map id (polar (bothBound l h))
  have ob : IsOpenEmbedding (b ∘ u) := openWithin hb.1
    (IsOpenEmbedding.id.prodMap (bothOpen l h)) op (by
      rintro _ ⟨p,rfl⟩
      change ‖(polar (bothBound l h) p.2).val‖ < R
      rw [norm_polar]
      linarith [p.2.2.property.1])
  let z : Both w := ⟨0,neg_lt_zero.mpr hw,hw⟩
  obtain ⟨Y,Z,_,oz,hy,hz,hsub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q)) (isCompact_singleton (x := z))
    ((J.open_image _ o bd).preimage (ob.continuous.comp
      (Homeomorph.prodAssoc _ _ _).continuous)) (by
        rintro ⟨p,t⟩ ⟨_,ht⟩
        change t = z at ht
        subst t
        have eq : u (p.1,p.2,z) = RimData.includeWall hR (rim p) :=
          Prod.ext rfl (Subtype.ext (by change (1-(0:ℝ)) • p.2.val = p.2.val; simp))
        exact ⟨_,sub (mem_range_self _),((congrArg b eq).trans (ag _)).symm⟩)
  obtain ⟨ε,hε,small⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.isOpenMap_subtype_val _ oz)
    0 ⟨z,hz (mem_singleton _),rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hε hw))] with r hr
  obtain ⟨he,hw'⟩ := lt_min_iff.mp (show r < min ε w from hr)
  let e : Both r → Both w := Set.inclusion (Ioo_subset_Ioo (neg_le_neg hw'.le) hw'.le)
  let v : PolarStrip k q r → PolarStrip k q w := Prod.map id (Prod.map id e)
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  have hit (p) : b (u (v p)) ∈ J.j '' U := by
    apply hsub (a := ((p.1,p.2.1),e p.2.2))
    refine ⟨hy (mem_univ _),?_⟩
    have hm : (e p.2.2).val ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨lt_trans (neg_lt_neg he) p.2.2.property.1,lt_trans p.2.2.property.2 he⟩
    obtain ⟨s,hs,eq⟩ := small hm
    exact (Subtype.ext eq : s = e p.2.2) ▸ hs
  choose f hf eq using hit
  have ef : J.j ∘ f = (b ∘ u) ∘ v := funext eq
  have of' : IsOpenEmbedding f := by
    have og := ob.comp (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap oe))
    change IsOpenEmbedding ((b ∘ u) ∘ v) at og
    rw [← ef] at og
    refine ⟨J.emb.of_comp_iff.mp og.isEmbedding,?_⟩
    have ho := og.isOpen_range
    rw [range_comp] at ho
    exact J.emb.isInducing.isOpen_iff.mpr ⟨_,ho,J.emb.injective.preimage_image _⟩
  refine ⟨⟨f,⟨of',?_⟩,hf,?_,?_⟩⟩
  · intro p n s F x _
    rw [J.smooth _ n s (f ∘ F) x rfl,← Function.comp_assoc,ef]
    refine Iff.trans ?_ (hb.2 _ n s (u ∘ v ∘ F) x rfl)
    change Good x (fun t => ((F t).1.val,(F t).2.1.val,(F t).2.2.val)) ↔
      Good x (fun t => ((F t).1.val,(polar (bothBound l h) (v (F t)).2).val))
    rw [goodPair,goodPair,goodPair,goodPolar (bothBound l h) (fun t => (v (F t)).2)]
    rfl
  · intro p
    have a' := (side (u (v p))).2
    change b _ ∈ range (J.j ∘ a) ↔ ‖(polar (bothBound l h) (v p).2).val‖ ≤ 1 at a'
    rw [← eq,range_comp,J.emb.injective.mem_set_image,norm_polar] at a'
    exact a'.trans (sub_le_self_iff _)
  · intro p y hy
    apply J.emb.injective
    rw [eq]
    have eu : u (v p) = RimData.includeWall hR (p.1,y) := Prod.ext rfl (Subtype.ext hy.symm)
    rw [eu]
    exact ag _

def flipStrip : Strip k q r ≃ₜ PolarStrip k q r where
  toFun p := (p.1.2,p.1.1,⟨-p.2.val,neg_lt_neg p.2.property.2,
    by linarith [p.2.property.1]⟩)
  invFun p := ((p.2.1,p.1),⟨-p.2.2.val,neg_lt_neg p.2.2.property.2,
    by linarith [p.2.2.property.1]⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv p := Prod.ext rfl (Prod.ext rfl (Subtype.ext (neg_neg _)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {C : AttachmentCharts T}

def lower (C : AttachmentCharts T) (hr : r < 1)
    (B : PolarChart T.N (T.foot i) (C.tube i) r) : Seam T i r where
  map := B.map ∘ flipStrip
  product := by
    refine ⟨B.product.1.comp flipStrip.isOpenEmbedding,?_⟩
    intro z n s f x _
    refine Iff.trans ?_ (B.product.2 _ n s (flipStrip ∘ f) x rfl)
    change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
      Good x (fun y => ((f y).1.2.val,(f y).1.1.val,-(f y).2.val))
    simp only [goodPair,goodNeg]
    tauto
  center p hp := B.radial _ _ (by
    change p.1.1.val = (1 - -p.2.val) • p.1.1.val
    simp [hp])
  sides p := by
    let t : PolarStrip k q r := flipStrip p
    have sd : B.map t ∈ range (T.foot i) ↔ p.2.val ≤ 0 :=
      (B.side t).trans neg_nonneg
    refine ⟨?_,sd⟩
    change B.map t ∈ T.keptSet ↔ _
    have radial (h : p.2.val ≤ 0) : ∃ z, B.map t = T.foot i z ∧ ‖z.2.val‖ = 1 + p.2.val := by
      obtain ⟨z,ez⟩ := sd.mpr h
      have pos : 0 < 1 + p.2.val := by
        have hl := p.2.property.1
        linarith [show r < 1 from by assumption]
      let y : Ball q 1 := ⟨(1 + p.2.val) • p.1.1.val,by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,p.1.1.property,mul_one]
        linarith⟩
      refine ⟨(p.1.2,y),B.radial t y (by change _ = (1 - -p.2.val) • _; rw [sub_neg_eq_add]; rfl),?_⟩
      change ‖(1 + p.2.val) • p.1.1.val‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,p.1.1.property,mul_one]
    constructor
    · intro h
      by_contra! hn
      obtain ⟨z,e,n⟩ := radial hn.le
      exact h (mem_iUnion.mpr ⟨i,z,show ‖z.2.val‖ < 1 by linarith,e.symm⟩)
    · intro h bad
      obtain ⟨j,z,hz,ez⟩ := mem_iUnion.mp bad
      by_cases eq : i = j
      · subst j
        obtain ⟨w,ew,n⟩ := radial (sd.mp ⟨_,ez⟩)
        have e := (T.framed i).1.injective (ez.trans ew)
        change ‖z.2.val‖ < 1 at hz
        rw [e] at hz
        linarith
      exact disjoint_left.mp (C.apart eq) (subset_closure (B.inside t))
        (subset_closure ((C.room j).2 ⟨_,ez⟩))

theorem coordinates (C : AttachmentCharts T) : Nonempty (Coordinates C) := by
  obtain ⟨a,ha,n⟩ := short_collar C
  have first := eventually_all.mpr fun i => polarCharts T.N T.compact (T.foot i) C.dim
    (T.framed i).1 (T.framed i).2 _ (C.room i).1 (C.room i).2
    ((C.inside i).mono_left subset_closure)
  have second := eventually_all.mpr fun i => polarCharts C.H.M C.H.compact (C.H.insert i)
    ((Nat.add_comm _ _).trans C.dim) (C.H.inserted i) (C.H.insertSmooth i) _
    (Tubes.room C i).1 (Tubes.room C i).2 ((Tubes.inside C i).mono_left subset_closure)
  have tend : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ch : ContinuousWithinAt (fun t : ℝ => 2*t) (Ioi 0) 0 := by fun_prop
      simpa only [mul_zero] using ch.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (show (0:ℝ) < 2 by norm_num) (show 0 < t from ht)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min (a/4) (1/4) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨r,hr,h,hb,hg⟩ := (eventually_mem_nhdsWithin.and
    (small.and ((tend.eventually first).and second))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  exact ⟨⟨r,hr,by linarith,fun p hp => n _ (by linarith),
    fun i => (hb i).some,fun i => (hg i).some⟩⟩

namespace Coordinates
variable (D : Coordinates C)

def frame : Frame C where
  width := 2*D.radius
  radius := D.radius
  pos := D.pos
  depth := D.depth
  near := D.near
  seams i := lower C (by linarith [D.depth]) (D.incoming i)
  side := le_rfl

lemma small : D.radius < 1 := by linarith [D.depth]

end Coordinates

namespace Upper
variable (B : Upper C i r) (hr : r < 1)

abbrev Side (q k : ℕ) (r : ℝ) := HandleData.Sphere q × HandleData.Sphere k × Half r

def inc (p : Side q k r) : PolarStrip q k r :=
  (p.1,p.2.1,⟨p.2.2.val,by linarith [p.2.2.property.1,p.2.2.property.2],p.2.2.property.2⟩)

lemma exists_wall (p : Side q k r) : B.map (inc p) ∈ range (C.H.insert i) :=
  (B.side _).mpr p.2.2.property.1

def face (p : Side q k r) := (B.exists_wall p).choose

lemma face_eq (p : Side q k r) : C.H.insert i (B.face p) = B.map (inc p) :=
  (B.exists_wall p).choose_spec

lemma face_zero (p : Side q k r) (h : p.2.2.val = 0) :
    B.face p = rim (p.1,p.2.1) :=
  (C.H.inserted i).injective ((B.face_eq p).trans (B.center _ h))

lemma face_edge (p : Side q k r) : ‖(B.face p).2.val‖ = 1 ↔ p.2.2.val = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [B.face_zero p h]; exact p.2.1.property⟩
  let u : PolarStrip q k r := ((B.face p).1,⟨_,h⟩,⟨0,by
    constructor <;> linarith [p.2.2.property.1,p.2.2.property.2]⟩)
  have e : inc p = u := B.product.1.injective ((B.face_eq p).symm.trans (B.center u rfl).symm)
  exact congrArg (fun x => x.2.2.val) e

lemma faceProd : openProduct (ambient (fun p => (p.1.val,p.2.1.val,p.2.2.val)))
    (wallPlots q k) B.face := by
  have e : C.H.insert i ∘ B.face = B.map ∘ inc := funext B.face_eq
  have ci : IsEmbedding (@inc k q r) := by
    have h : IsEmbedding (fun t : Half r => (⟨t.val,by
        constructor <;> linarith [t.property.1,t.property.2]⟩ : Both r)) :=
      .of_comp (g := Subtype.val) (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
    exact IsEmbedding.id.prodMap (IsEmbedding.id.prodMap h)
  have ef : IsEmbedding B.face := (C.H.inserted i).of_comp_iff.mp
    (e.symm ▸ B.product.1.isEmbedding.comp ci)
  have ran : range B.face = C.H.insert i ⁻¹' range B.map := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(B.face_eq p).symm⟩
    rintro ⟨p,hp⟩
    have h := (B.side p).mp ⟨_,hp.symm⟩
    let u : Side q k r := (p.1,p.2.1,⟨p.2.2.val,h,p.2.2.property.2⟩)
    exact ⟨u,(C.H.inserted i).injective ((B.face_eq u).trans hp)⟩
  refine ⟨⟨ef,ran.symm ▸ B.product.1.isOpen_range.preimage (C.H.inserted i).continuous⟩,?_⟩
  intro z n s f x _
  refine Iff.trans ?_ (C.H.insertSmooth i _ n s (B.face ∘ f) x rfl).symm
  rw [← Function.comp_assoc,e]
  exact B.product.2 _ n s (inc ∘ f) x rfl

def leftMap : Rim q k × leftHalf r → C.H.M.X × I :=
  Prod.map B.map (height hr) ∘ leftSplit

lemma leftProd (P : Pieces C.H) :
    openProduct (seamPlots q k _) P.reverse.cylPlots (B.leftMap hr) := by
  refine ⟨((B.product.1.prodMap (heightOpen hr)).comp leftSplit.isOpenEmbedding),?_⟩
  intro z n s f x _
  refine (goodSeam (x := x) f).trans ?_
  let u := fun y => (leftSplit (f y)).1
  change _ ↔ charts C.H.M.smooth s (B.map ∘ u) x ∧ Good x (fun y => 1 - (f y).2.val.1)
  rw [goodOneSub]
  refine Iff.trans ?_ (and_congr (B.product.2 _ n s u x rfl) Iff.rfl)
  change _ ↔ Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.2)) ∧ _
  rw [goodPair,goodPair]
  tauto

def rearrange : (Rim q k × quadrant r) ≃ₜ Side q k r × Half r :=
  rightSplit.trans {
    toFun := fun p => ((p.1.1,p.2),p.1.2)
    invFun := fun p => ((p.1.1,p.2),p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

def spread (p : Wall q k × Half r) : Handle q k :=
  (polar (halfBound hr) (p.1.1,p.2),p.1.2)

def rightMap : Rim q k × quadrant r → Handle q k :=
  spread hr ∘ Prod.map B.face id ∘ rearrange

lemma rightProd : openProduct (seamPlots q k _) (handlePlots q k) (B.rightMap hr) := by
  let e : (Wall q k × Half r) ≃ₜ (HandleData.Sphere q × Half r) × Disk k :=
    { toFun := fun p => ((p.1.1,p.2),p.1.2)
      invFun := fun p => ((p.1.1,p.2),p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : IsOpenEmbedding (@spread k q r hr) :=
    ((halfOpen hr).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding
  refine ⟨he.comp ((B.faceProd.1.prodMap IsOpenEmbedding.id).comp rearrange.isOpenEmbedding),?_⟩
  intro z n s f x _
  let u := fun y => (rearrange (f y)).1
  let v := fun y => ((B.face (u y)).1,(rearrange (f y)).2)
  have h := B.faceProd.2 _ n s u x rfl
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.2)) ↔
    Good x (fun y => ((B.face (u y)).1.val,(B.face (u y)).2.val)) at h
  simp only [goodPair] at h
  refine (goodSeam (x := x) f).trans ?_
  change _ ↔ Good x (fun y => ((polar (halfBound hr) (v y)).val,(B.face (u y)).2.val))
  rw [goodPair,goodPolar (halfBound hr) v]
  change _ ↔ (Good x (fun y => (B.face (u y)).1.val) ∧
    Good x (fun y => -(f y).2.val.1)) ∧ _
  rw [goodNeg]
  tauto

lemma right_wall (p : Rim q k × quadrant r) (h : p.2.val.1 = 0) :
    B.rightMap hr p = wall (B.face (rearrange p).1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1 - -p.2.val.1) • (B.face (rearrange p).1).1.val = _
  simp only [h,neg_zero,sub_zero,one_smul]
  rfl

lemma onWall (p : Rim q k × quadrant r) :
    B.rightMap hr p ∈ range wall ↔ p.2.val.1 = 0 := by
  refine ⟨?_,fun h => ⟨_,(B.right_wall hr p h).symm⟩⟩
  rintro ⟨w,hw⟩
  have h : ‖(B.rightMap hr p).1.val‖ = 1 - -p.2.val.1 :=
    norm_polar (halfBound hr) ((B.face (rearrange p).1).1,(rearrange p).2)
  rw [← hw,show ‖(wall w).1.val‖ = 1 from w.1.property] at h
  linarith

lemma right_free (p : Rim q k × quadrant r) (h : p.2.val.2 = 0) :
    B.rightMap hr p = SurgeryData.free (p.1.2,(right hr p).1) := by
  change (polar (halfBound hr) ((B.face (rearrange p).1).1,(rearrange p).2),
    (B.face (rearrange p).1).2) = _
  rw [B.face_zero _ h]
  rfl

lemma overlap (P : Pieces C.H) (p : Rim q k × quadrant r) (l : Rim q k × leftHalf r)
    (hl : p.1 = l.1) (he : p.2.val = l.2.val) :
    P.cyl (B.leftMap hr l) = P.disk i (B.rightMap hr p) := by
  have h : p.2.val.1 = 0 := le_antisymm p.2.property.2.1 (he.symm ▸ l.2.property.2)
  refine (P.glue i _ _).mpr ⟨B.face (rearrange p).1,Prod.ext ?_ ?_,(B.right_wall hr p h).symm⟩
  · rw [B.face_eq]
    apply congrArg B.map
    apply Prod.ext
    · exact congrArg (fun z : Rim q k => z.1) hl.symm
    apply Prod.ext
    · exact congrArg (fun z : Rim q k => z.2) hl.symm
    exact Subtype.ext (congrArg (fun z : Plane => z.2) he.symm)
  · apply Subtype.ext
    change 1 - l.2.val.1 = 1
    rw [← he,h,sub_zero]

end Upper

namespace Coordinates
variable (D : Coordinates C) (P : Pieces C.H) (B : Upper C i D.radius)

def fit
    (old : ∀ p, P.cyl (B.leftMap D.small p) =
      D.frame.patchMap i (p.1, change _ (il p.2)))
    (block : ∀ p, P.disk i (B.rightMap D.small p) =
      D.frame.patchMap i (p.1, change _ (ir p.2))) :
    D.frame.Fit P i where
  left := B.leftMap D.small
  right := B.rightMap D.small
  leftProduct := B.leftProd D.small P
  rightProduct := B.rightProd D.small
  leftFace := by
    intro p
    rw [Subtype.ext_iff]
    change 1 - p.2.val.1 = 1 ↔ _
    constructor <;> intro h <;> linarith
  rightWall := B.onWall D.small
  rightFree p := B.face_edge (Upper.rearrange p).1
  center p h := by
    rw [B.right_wall _ p (congrArg Prod.fst h),B.face_zero _ (congrArg Prod.snd h)]
    rfl
  oldChart := old
  blockChart := block

lemma free_agreement (p : Rim q k × quadrant D.radius) (h : p.2.val.2 = 0) :
    P.disk i (B.rightMap D.small p) =
      D.frame.patchMap i (p.1,change _ (ir p.2)) := by
  rw [B.right_free _ p h,P.free]
  let v := split D.frame.side D.frame.depth (change D.frame.radius (ir p.2))
  have ev : v.1.val = p.2.val.1 := sub_eq_self.mpr h
  have ez : v.2 = 0 := by
    apply Subtype.ext
    change p.2.val.1 + p.2.val.2 + Real.sqrt (p.2.val.1^2+p.2.val.2^2) = 0
    rw [h,zero_pow (by decide : 2 ≠ 0),add_zero,add_zero,Real.sqrt_sq_eq_abs,
      abs_of_nonpos p.2.property.2.1,add_neg_cancel]
  let u := flipStrip (p.1,v.1)
  have eq : (D.incoming i).map u = T.foot i (p.1.2,(right D.small p).1) := by
    apply (D.incoming i).radial
    change (1 - -p.2.val.1) • p.1.1.val = (1 - -v.1.val) • p.1.1.val
    rw [ev]
  change _ = C.start.map (bottomEquiv C ((D.incoming i).map u),v.2)
  rw [ez,eq,C.start.zero]
  rfl

lemma kept_agreement (align : D.Aligned B)
    (p : Rim q k × leftHalf D.radius) (h : p.2.val.1 = 0) (le : p.2.val.2 ≤ 0) :
    P.cyl (B.leftMap D.small p) =
      D.frame.patchMap i (p.1,change _ (il p.2)) := by
  let v := split D.frame.side D.frame.depth (change D.frame.radius (il p.2))
  have ev : v.1.val = -p.2.val.2 := by
    change p.2.val.1 - p.2.val.2 = _
    rw [h,zero_sub]
  have ez : v.2 = 0 := by
    apply Subtype.ext
    change p.2.val.1 + p.2.val.2 + Real.sqrt (p.2.val.1^2+p.2.val.2^2) = 0
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_add,zero_add,Real.sqrt_sq_eq_abs,
      abs_of_nonpos le,add_neg_cancel]
  let u := flipStrip (p.1,v.1)
  obtain ⟨x,ex,hx⟩ := align (leftSplit p).1 le u.2.2 (by
    change -v.1.val = p.2.val.2
    rw [ev,neg_neg])
  have e : B.leftMap D.small p = (C.H.keep x,1) := by
    refine Prod.ext ex (Subtype.ext ?_)
    change 1 - p.2.val.1 = 1
    rw [h,sub_zero]
  rw [e,P.one]
  change _ = C.start.map (bottomEquiv C ((D.incoming i).map u),v.2)
  rw [ez,C.start.zero,hx]
  rfl

end Coordinates

open Reorder.Germs.Extension
open SmoothManifolds

private theorem extend_kept {d : ℕ} {A : Atlas X (d+1+1)}
    {T : Trace A S k q m} (C : AttachmentCharts T) (i : Fin m)
    (K : Set T.N.X) (ck : IsCompact K) (cl : K ⊆ closure (interior K))
    (sub : K ⊆ T.keptSet) (loc : K ⊆ C.tube i) (ne : K.Nonempty) :
    ∃ (f : T.N.X → C.H.M.X) (U : Set T.N.X), IsOpen U ∧ K ⊆ U ∧
      InjOn f U ∧ (∀ x ∈ U, Regular T.N C.H.M f x) ∧
      ∀ x : ↥T.keptSet, x.val ∈ K → f x.val = C.H.keep x := by
  let j : K → ↥T.keptSet := Set.inclusion sub
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  obtain ⟨x,hx⟩ := ne
  let : Nonempty T.N.X := ⟨x⟩
  let : Nonempty C.H.M.X := ⟨C.H.keep (j ⟨x,hx⟩)⟩
  have hi : range (Subtype.val : K → T.N.X) ⊆ manifoldInterior T.N.smooth := by
    rw [Subtype.range_val,← compl_intrinsicBoundary]
    exact fun y hy => disjoint_left.mp (C.inside i) (subset_closure (loc hy))
  have hj : range (C.H.keep ∘ j) ⊆ manifoldInterior C.H.M.smooth := by
    rw [← compl_intrinsicBoundary]
    rintro _ ⟨z,rfl⟩
    exact disjoint_left.mp (Tubes.inside C i) (subset_closure
      (show C.H.keep (j z) ∈ Tubes.tube C i from Or.inr ⟨j z,loc z.property,rfl⟩))
  obtain ⟨f,U,e,o,b,a,h⟩ := around (Y := T.N) (Z := C.H.M)
    IsEmbedding.subtypeVal (C.H.kept.comp (IsEmbedding.inclusion sub)) hi hj
    (by simpa only [Subtype.range_val] using cl)
    (fun p z => C.H.keepSmooth _ _ _ (j ∘ p) z rfl)
  rw [Subtype.range_val] at b
  exact ⟨f,U,o,b,a,h,fun y hy => congrFun e ⟨y.val,hy⟩⟩

private theorem band_closed (L : Seam T i r) {a : ℝ} (ha : 0 < a) (ar : a < r) :
    let K := L.map '' {p | p.2.val ∈ Icc 0 a}
    IsCompact K ∧ K ⊆ closure (interior K) := by
  let t : Strip k q r → ℝ := fun p => p.2.val
  have ot : IsOpenMap t := isOpen_Ioo.isOpenMap_subtype_val.comp isOpenMap_snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_snd
  have co : IsCompact (t ⁻¹' Icc 0 a) := by
    let e : Icc (0:ℝ) a → Both r :=
      Set.inclusion (Icc_subset_Ioo (neg_lt_zero.mpr (ha.trans ar)) ar)
    have he : range e = (Subtype.val : Both r → ℝ) ⁻¹' Icc 0 a := by
      ext x
      exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun h => ⟨⟨x.val,h⟩,rfl⟩⟩
    have c : Continuous e := continuous_subtype_val.subtype_mk _
    have g := (isCompact_univ (X := Rim q k)).prod (isCompact_range c)
    rw [he] at g
    exact g.of_isClosed_subset (isClosed_Icc.preimage ct) (fun p hp => ⟨mem_univ _,hp⟩)
  refine ⟨co.image L.product.1.continuous,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have h : z ∈ closure (t ⁻¹' Ioo 0 a) := by
    rw [← ot.preimage_closure_eq_closure_preimage ct,closure_Ioo ha.ne]
    exact hz
  refine closure_mono ?_ (image_closure_subset_closure_image L.product.1.continuous ⟨z,h,rfl⟩)
  exact interior_maximal (image_mono (preimage_mono Ioo_subset_Icc_self))
    (L.product.1.isOpenMap _ (isOpen_Ioo.preimage ct))

private theorem narrow_strip (hr : 0 < r) (U : Set (Strip k q r))
    (hu : IsOpen U) (hz : ∀ p : Strip k q r, p.2.val = 0 → p ∈ U) :
    ∃ a : ℝ, 0 < a ∧ ∀ p : Strip k q r, |p.2.val| < a → p ∈ U := by
  let t : Both r := ⟨0,neg_lt_zero.mpr hr,hr⟩
  obtain ⟨V,W,_,ow,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim q k)) (isCompact_singleton (x := t)) hu (by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      change y = t at hy
      subst y
      exact hz _ rfl)
  obtain ⟨a,ha,h⟩ := Metric.isOpen_iff.mp ow t (hw (mem_singleton _))
  refine ⟨a,ha,fun p hp => sub ⟨hv (mem_univ _),h ?_⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show t.val = 0 from rfl,sub_zero]
  exact hp

set_option maxHeartbeats 600000 in
private theorem extend_seam {d : ℕ} {A : Atlas X (d+1+1)}
    {T : Trace A S k q m} (C : AttachmentCharts T) (hk : 0 < k) (hq : 0 < q)
    (L : Seam T i r) (hr : 0 < r) (loc : ∀ p, L.map p ∈ C.tube i) :
    ∃ (f : T.N.X → C.H.M.X) (a : ℝ), 0 < a ∧
      InjOn f (L.map '' {p | |p.2.val| < a}) ∧
      ∀ p : Strip k q r, |p.2.val| < a →
        Regular T.N C.H.M f (L.map p) ∧
        (f (L.map p) ∈ range (C.H.insert i) ↔ p.2.val ≤ 0) ∧
        (0 ≤ p.2.val → ∃ x : ↥T.keptSet, f (L.map p) = C.H.keep x ∧ x.val = L.map p) := by
  obtain ⟨b,hb,br⟩ := exists_between hr
  let K := L.map '' {p | p.2.val ∈ Icc 0 b}
  obtain ⟨ck,cl⟩ := band_closed L hb br
  have sub : K ⊆ T.keptSet := by
    rintro _ ⟨p,hp,rfl⟩
    exact (L.sides p).1.mpr hp.1
  have sphere (n : ℕ) (hn : 0 < n) : Nonempty (HandleData.Sphere n) :=
    ⟨⟨EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  obtain ⟨x⟩ := sphere q hq
  obtain ⟨y⟩ := sphere k hk
  let z : Strip k q r := ((x,y),⟨0,neg_lt_zero.mpr hr,hr⟩)
  obtain ⟨f,U,o,u,inj,reg,ag⟩ := extend_kept C i K ck cl sub
    (by rintro _ ⟨p,_,rfl⟩; exact loc p) ⟨_,z,⟨le_rfl,hb.le⟩,rfl⟩
  let V := L.map '' {p | p.2.val < b}
  have ov : IsOpen V := L.product.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp continuous_snd) continuous_const)
  have vk (w : ↥T.keptSet) (h : w.val ∈ V) : w.val ∈ K := by
    obtain ⟨p,hp,e⟩ := h
    exact ⟨p,⟨(L.sides p).1.mp (e.symm ▸ w.property),le_of_lt hp⟩,e⟩
  obtain ⟨O,oo,eo⟩ := C.H.kept.isInducing.isOpen_iff.mp (ov.preimage
    (continuous_subtype_val (p := fun x => x ∈ T.keptSet)))
  let W := U ∩ f ⁻¹' (O ∩ Tubes.tube C i)
  have cf : ContinuousOn f U := fun w hw => (show ContinuousAt f w from
    (reg w hw).1.le).continuousWithinAt
  have ow : IsOpen W := cf.isOpen_inter_preimage o (oo.inter (Tubes.room C i).1)
  obtain ⟨a,ha,h⟩ := narrow_strip hr (L.map ⁻¹' (V ∩ W))
    ((ov.inter ow).preimage L.product.1.continuous) (by
      intro p hp
      have pv : L.map p ∈ V := ⟨p,show p.2.val < b by rwa [hp],rfl⟩
      let w : ↥T.keptSet := ⟨L.map p,(L.sides p).1.mpr hp.ge⟩
      have wk := vk w pv
      refine ⟨pv,u wk,?_⟩
      change f w.val ∈ O ∩ Tubes.tube C i
      rw [ag w wk]
      exact ⟨show w ∈ C.H.keep ⁻¹' O by rw [eo]; exact pv,Or.inr ⟨w,loc p,rfl⟩⟩)
  refine ⟨f,a,ha,inj.mono ?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (h p hp).2.1
  intro p hp
  obtain ⟨pv,pu,po,pt⟩ := h p hp
  have keep (le : 0 ≤ p.2.val) :
      ∃ w : ↥T.keptSet, f (L.map p) = C.H.keep w ∧ w.val = L.map p := by
    let w : ↥T.keptSet := ⟨_,(L.sides p).1.mpr le⟩
    exact ⟨w,ag w (vk w pv),rfl⟩
  refine ⟨reg _ pu,⟨?_,?_⟩,keep⟩
  · rintro ⟨v,hv⟩
    by_contra! hn
    obtain ⟨w,ew,hw⟩ := keep hn.le
    obtain ⟨l,hl,_⟩ := (C.H.meet _ _ _).mp (ew.symm.trans hv.symm)
    exact hn.not_ge ((L.sides p).2.mp ⟨_,hl.symm.trans hw⟩)
  · intro le
    rcases pt with hi|⟨w,_,ew⟩
    · exact hi
    have wo : w ∈ C.H.keep ⁻¹' O := by change C.H.keep w ∈ O; rw [ew]; exact po
    rw [eo] at wo
    have wk := vk w wo
    have e := inj (u wk) pu ((ag w wk).trans ew)
    have eq := le_antisymm le ((L.sides p).1.mp (e ▸ w.property))
    exact ⟨_,((C.H.meet w i _).mpr ⟨p.1.swap,e.trans (L.center p eq),rfl⟩).symm.trans ew⟩

private def narrowPolar {N : Body.{0} d} {a : Wall k q → N.X} {U : Set N.X}
    (B : PolarChart N a U r) {s : ℝ} (h : s ≤ r) : PolarChart N a U s := by
  let e : Both s → Both r := Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h)
  let v : PolarStrip k q s → PolarStrip k q r := Prod.map id (Prod.map id e)
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  refine ⟨B.map ∘ v,⟨B.product.1.comp (IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.id.prodMap oe)),?_⟩,fun p => B.inside _,fun p => B.side _,
    fun p y hy => B.radial _ y hy⟩
  intro z n D f x _
  exact B.product.2 _ n D (v ∘ f) x rfl

private def turn (q k : ℕ) (s : ℝ) : PolarStrip q k s ≃ₜ Strip k q s where
  toFun p := ((p.1,p.2.1),⟨-p.2.2.val,neg_lt_neg p.2.2.property.2,
    by linarith [p.2.2.property.1]⟩)
  invFun p := (p.1.1,p.1.2,⟨-p.2.val,neg_lt_neg p.2.property.2,
    by linarith [p.2.property.1]⟩)
  left_inv p := Prod.ext rfl (Prod.ext rfl (Subtype.ext (neg_neg _)))
  right_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 700000 in
private theorem paired {d : ℕ} {A : Atlas X (d+1+1)}
    {T : Trace A S k q m} (C : AttachmentCharts T) (hk : 0 < k) (hq : 0 < q)
    (B : PolarChart T.N (T.foot i) (C.tube i) r) (hr : 0 < r) (l : r < 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∃ (P : PolarChart T.N (T.foot i) (C.tube i) (2*s)) (Q : Upper C i s),
      ∀ p : PolarStrip q k s, p.2.2.val ≤ 0 →
      ∀ t : Both (2*s), t.val = p.2.2.val →
      ∃ x : ↥T.keptSet, Q.map p = C.H.keep x ∧ x.val = P.map (p.2.1,p.1,t) := by
  let L := lower C l B
  obtain ⟨f,a,ha,inj,h⟩ := extend_seam C hk hq L hr (fun p => B.inside _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (lt_min ha (half_pos hr)))] with s hs
  obtain ⟨sa,sr⟩ := lt_min_iff.mp (show s < min a (r/2) from hs)
  have le : s ≤ r := by linarith
  let e : Both s → Both r := Set.inclusion (Ioo_subset_Ioo (neg_le_neg le) le)
  let u : PolarStrip q k s → Strip k q r := Prod.map id e ∘ turn q k s
  let g := L.map ∘ u
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  have og : IsOpenEmbedding g := L.product.1.comp
    ((IsOpenEmbedding.id.prodMap oe).comp (turn q k s).isOpenEmbedding)
  have small (p) : |(u p).2.val| < a := abs_lt.mpr (by
    change -a < -p.2.2.val ∧ -p.2.2.val < a
    constructor <;> linarith [p.2.2.property.1,p.2.2.property.2])
  have reg (p) : Regular T.N C.H.M f (g p) := (h _ (small p)).1
  have nh (p) : Filter.map (f ∘ g) (𝓝 p) = 𝓝 ((f ∘ g) p) := by
    rw [← Filter.map_map,og.map_nhds_eq]
    exact (reg p).1
  have op : IsOpenEmbedding (f ∘ g) := by
    refine .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.mpr fun p => (nh p).le) ?_
      (isOpenMap_iff_nhds_le.mpr fun p => (nh p).ge)
    exact fun p z eq => og.injective (inj ⟨_,small p,rfl⟩ ⟨_,small z,rfl⟩ eq)
  refine ⟨narrowPolar B (show 2*s ≤ r by linarith),
    ⟨f ∘ g,⟨op,?_⟩,?_,?_⟩,?_⟩
  · intro z n D F x _
    have hg := L.product.2 _ n D (u ∘ F) x rfl
    have eq : Good x (fun y => ((F y).1.val,(F y).2.1.val,(F y).2.2.val)) ↔
        charts T.N.smooth D (g ∘ F) x := by
      refine Iff.trans ?_ hg
      change _ ↔ Good x (fun y => ((F y).1.val,(F y).2.1.val,-(F y).2.2.val))
      simp only [goodPair,goodNeg]
    refine eq.trans ?_
    have iff (c : ContinuousAt (g ∘ F) x) := (reg (F x)).2.2 (g ∘ F) x rfl c
    exact ⟨fun b => (iff b.1).mp b,fun b =>
      (iff (og.continuous.continuousAt.comp (op.isInducing.continuousAt_iff.mpr b.1))).mpr b⟩
  · intro p
    exact (h _ (small p)).2.1.trans neg_nonpos
  · intro p hp
    have hz : (u p).2.val = 0 := neg_eq_zero.mpr hp
    obtain ⟨w,ew,hw⟩ := (h _ (small p)).2.2 hz.ge
    exact ew.trans ((C.H.meet _ _ _).mpr ⟨(p.2.1,p.1),hw.trans (L.center _ hz),rfl⟩)
  · intro p hp t ht
    obtain ⟨w,ew,hw⟩ := (h _ (small p)).2.2 (neg_nonneg.mpr hp)
    refine ⟨w,ew,hw.trans (congrArg B.map (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))⟩
    change - -p.2.2.val = t.val
    rw [neg_neg,ht]

/-- Restrict all extended charts to a single arbitrarily short interval. -/
theorem aligned_coordinates (C : AttachmentCharts T) (hk : 0 < k) (hq : 0 < q) :
    ∀ ε : ℝ, 0 < ε → ∃ D : Coordinates C, D.radius < ε ∧
      ∃ B : ∀ i, Upper C i D.radius, ∀ i, D.Aligned (B i) := by
  cases d with
  | zero =>
    have := C.dim
    omega
  | succ d =>
    intro ε he
    obtain ⟨D⟩ := coordinates C
    have first := eventually_all.mpr fun i =>
      paired C hk hq (D.incoming i) (by linarith [D.pos]) (by linarith [D.depth])
    have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < min ε D.radius :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min he D.pos))
    obtain ⟨s,hs,h,b⟩ := (eventually_mem_nhdsWithin.and (small.and first)).exists
    obtain ⟨se,sd⟩ := lt_min_iff.mp h
    choose P Q ag using b
    let E : Coordinates C := ⟨s,hs,by linarith [D.depth],
      fun p hp => D.near p (by linarith),P,fun i => narrowPolar (D.outgoing i) sd.le⟩
    exact ⟨E,se,Q,ag⟩
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
