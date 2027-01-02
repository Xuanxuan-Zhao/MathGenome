import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleCollars

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Set Filter
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Correction
variable (E : T.Enlargement)

lemma unique {i j : Fin m} {x : X} (hi : x ∈ E.block i) (hj : x ∈ E.block j) :
    i = j := by
  by_contra ne
  rcases hi with ⟨p,hp,rfl⟩ | ⟨u,rfl⟩
  · rcases hj with ⟨v,hv,e⟩ | ⟨v,e⟩
    · cases T.cylinder.injective e
      exact disjoint_left.mp (E.apart ne) hp hv
    obtain ⟨w,rfl,_⟩ := (T.glue j p v).mp e.symm
    exact disjoint_left.mp (E.apart ne) hp (Or.inl (mem_range_self _))
  rcases hj with ⟨v,hv,e⟩ | h
  · obtain ⟨w,rfl,_⟩ := (T.glue i v u).mp e
    exact disjoint_left.mp (E.apart ne) (Or.inl (mem_range_self _)) hv
  exact disjoint_left.mp (T.separate ne) (mem_range_self _) h

lemma off_side (i : Fin m) : Disjoint (E.block i) S := by
  apply disjoint_left.mpr
  rintro _ (⟨p,hp,rfl⟩|h) hs
  · rcases hp with h|h
    · exact disjoint_left.mp (T.interiorFeet i) h ((T.fixed _).mp hs)
    exact disjoint_left.mp (E.inside i) h ((T.fixed _).mp hs)
  exact disjoint_left.mp (T.away i) h hs

lemma closed [T2Space X] (i : Fin m) : IsClosed (E.block i) := by
  have h : IsCompact (E.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).union (isCompact_range (E.emb i).continuous)
  have a : IsCompact {z : T.N.X × I | z.1 ∈ E.footprint i} := by
    rw [show {z : T.N.X × I | z.1 ∈ E.footprint i} = E.footprint i ×ˢ (univ : Set I) by ext; simp]
    exact h.prod isCompact_univ
  exact ((a.image T.cylinder.continuous).union (isCompact_range (T.disks i).continuous)).isClosed

end Correction

/-- A change of parametrization of one closed block. Its map is extended by
the identity. Only continuity relative to the trace is required. -/
structure Correction (E : T.Enlargement) (i : Fin m) where
  map : X → X
  cont : ContinuousOn map T.region
  inj : Function.Injective map
  onto : map '' E.block i = E.block i
  fixed : ∀ x, x ∉ E.block i → map x = x
  ends : ∀ x ∈ T.low ∪ T.high ∪ E.exterior, map x = x

namespace Correction
variable {E : T.Enlargement} (F : ∀ i, Correction E i)

def combine (x : X) : X :=
  if h : ∃ i, x ∈ E.block i then (F h.choose).map x else x

lemma on_block {x : X} {i} (hx : x ∈ E.block i) : combine F x = (F i).map x := by
  have h : ∃ i, x ∈ E.block i := ⟨i,hx⟩
  rw [combine,dite_eq_left h,unique E h.choose_spec hx]

lemma elsewhere {x : X} (hx : x ∉ ⋃ i, E.block i) : combine F x = x :=
  dite_eq_right (fun h => hx (mem_iUnion.mpr h))

lemma image_block (i) : combine F '' E.block i = E.block i :=
  (Set.EqOn.image_eq (show EqOn (combine F) (F i).map (E.block i) from
    fun _ hx => on_block F hx)).trans (F i).onto

lemma preserves (x : X) (i) : combine F x ∈ E.block i ↔ x ∈ E.block i := by
  refine ⟨fun h => ?_, fun hx => image_block F i ▸
    (show combine F x ∈ combine F '' E.block i from mem_image_of_mem _ hx)⟩
  by_cases hx : x ∈ ⋃ j, E.block j
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hz : combine F x ∈ E.block j := by
      rw [← image_block F j]
      exact mem_image_of_mem _ hj
    rw [unique E h hz]
    exact hj
  rwa [elsewhere F hx] at h

lemma injective : Function.Injective (combine F) := by
  intro x y e
  by_cases hx : x ∈ ⋃ i, E.block i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hy := (preserves F y i).mp (e ▸ (preserves F x i).mpr hi)
    rw [on_block F hi,on_block F hy] at e
    exact (F i).inj e
  have hy : y ∉ ⋃ i, E.block i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨i,(preserves F x i).mp (e.symm ▸ (preserves F y i).mpr hi)⟩)
  rwa [elsewhere F hx,elsewhere F hy] at e

lemma ends_fixed {x : X} (h : x ∈ T.low ∪ T.high ∪ E.exterior) : combine F x = x := by
  unfold combine
  split
  · exact (F _).ends x h
  rfl

lemma side (x : X) : combine F x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ ⋃ i, E.block i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have a := disjoint_left.mp (off_side E i)
    exact iff_of_false (a ((preserves F x i).mpr hi)) (a hi)
  rw [elsewhere F hx]

variable [T2Space X]

lemma germ {x : X} {i} (h : x ∈ E.block i) :
    combine F =ᶠ[𝓝 x] (F i).map := by
  have cl := isClosed_iUnion_of_finite fun j : {j // j ≠ i} => closed E j.val
  have hx : x ∉ ⋃ j : {j // j ≠ i}, E.block j.val := by
    intro bad
    obtain ⟨j,hj⟩ := mem_iUnion.mp bad
    exact j.property (unique E hj h)
  filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy
  by_cases hi : y ∈ E.block i
  · exact on_block F hi
  rw [(F i).fixed y hi]
  apply elsewhere
  intro bad
  obtain ⟨j,hj⟩ := mem_iUnion.mp bad
  exact hy (mem_iUnion.mpr ⟨⟨j,fun e => hi (e ▸ hj)⟩,hj⟩)

lemma continuous : ContinuousOn (combine F) T.region := by
  intro x hx
  by_cases h : x ∈ ⋃ i, E.block i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ((F i).cont x hx).congr_of_eventuallyEq ((germ F hi).filter_mono nhdsWithin_le_nhds)
      (on_block F hi)
  have eq : combine F =ᶠ[𝓝 x] id := by
    filter_upwards [(isClosed_iUnion_of_finite (closed E)).isOpen_compl.mem_nhds h] with y hy
    exact elsewhere F hy
  exact (continuousAt_id.congr eq.symm).continuousWithinAt

omit [T2Space X] in
lemma matches_germ {Y : Type} [TopologicalSpace Y] {P : Plots Y}
    {u v : Y → X} {z : Y} (eu : IsEmbedding u) (ev : IsEmbedding v)
    (e : u =ᶠ[𝓝 z] v) (h : matchesAt P (tests A) v z) :
    matchesAt P (tests A) u z := by
  intro n s f x hx
  refine (h n s f x hx).trans ?_
  by_cases hc : ContinuousAt f x
  · have a : v ∘ f =ᶠ[𝓝 x] u ∘ f := e.symm.comp_tendsto (hx ▸ hc : Tendsto f (𝓝 x) (𝓝 z))
    simp only [tests]
    rw [a.eq_of_nhds]
    refine and_congr (continuousAt_congr a) ?_
    exact forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => (a.fun_comp b.coord).congr_right
  exact iff_of_false (fun a => hc (ev.continuousAt_iff.mpr a.1))
    (fun a => hc (eu.continuousAt_iff.mpr a.1))

variable (C : AttachmentCharts T)

lemma embed {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {f : Y → X}
    (e : IsEmbedding f) (h : range f ⊆ T.region) : IsEmbedding (combine F ∘ f) :=
  (((continuous F).comp_continuous e.continuous (fun y => h (mem_range_self y))).isClosedEmbedding
    ((injective F).comp e.injective)).isEmbedding

lemma cyl_inside (z : C.H.M.X × I) (i) (hz : z.1 ∈ Tubes.transfer C i (E.footprint i)) :
    (RadialTurn.pieces C).cyl z ∈ E.block i := by
  rw [← RadialTurn.sweep C E i]
  exact Or.inl ⟨z,hz,rfl⟩

lemma disk_inside (i) (z : Handle q k) : (RadialTurn.pieces C).disk i z ∈ E.block i := by
  rw [← RadialTurn.sweep C E i]
  exact Or.inr (mem_range_self z)

lemma cylinder : IsEmbedding (combine F ∘ (RadialTurn.pieces C).cyl) := by
  let := C.H.compact
  apply embed F (RadialTurn.pieces C).cylinder
  rw [← RadialTurn.region C E]
  exact subset_union_left

lemma disks (i) : IsEmbedding (combine F ∘ (RadialTurn.pieces C).disk i) :=
  embed F ((RadialTurn.pieces C).disks i) (by
    rintro _ ⟨z,rfl⟩
    exact Block.block_in E i (disk_inside (E := E) C i z))

/-- Smoothness needed on one block, expressed in the raw cylinder coordinates. -/
def CylinderSmooth (i : Fin m) (G : Correction E i) : Prop :=
  ∀ z : C.H.M.X × I, (RadialTurn.pieces C).cyl z ∈ E.block i →
    (∀ j w, z ≠ (C.H.insert j w,1)) →
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) z

lemma original (h : ∀ i, CylinderSmooth C i (F i)) (z : C.H.M.X × I)
    (hz : ∀ i w, z ≠ (C.H.insert i w,1)) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (combine F ∘ (RadialTurn.pieces C).cyl) z := by
  let P := RadialTurn.pieces C
  by_cases a : P.cyl z ∈ ⋃ i, E.block i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp a
    have b : IsEmbedding ((F i).map ∘ P.cyl) := by
      let := C.H.compact
      have sub : range P.cyl ⊆ T.region := by
        rw [← RadialTurn.region C E]
        exact subset_union_left
      exact (((F i).cont.comp_continuous P.cylinder.continuous
        (fun y => sub (mem_range_self y))).isClosedEmbedding ((F i).inj.comp P.cylinder.injective)).isEmbedding
    exact matches_germ (cylinder F C) b ((germ F hi).comp_tendsto
      (P.cylinder.continuous.tendsto z)) (h i z hi hz)
  have far : z.1 ∉ ⋃ i, range (C.H.insert i) := by
    intro bad
    obtain ⟨i,hi⟩ := mem_iUnion.mp bad
    exact a (mem_iUnion.mpr ⟨i,cyl_inside C z i (Or.inl hi)⟩)
  apply matches_germ (cylinder F C) P.cylinder _ (P.product z far)
  filter_upwards [P.cylinder.continuous.continuousAt.preimage_mem_nhds
    ((isClosed_iUnion_of_finite (closed E)).isOpen_compl.mem_nhds a)] with y hy
  exact elsewhere F hy

variable (sm : ∀ i, CylinderSmooth C i (F i))

def pieces (sm : ∀ i, CylinderSmooth C i (F i)) : Pieces C.H where
  cyl := combine F ∘ (RadialTurn.pieces C).cyl
  disk i := combine F ∘ (RadialTurn.pieces C).disk i
  cylinder := cylinder F C
  disks := disks F C
  separate i j ne := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    exact disjoint_left.mp ((RadialTurn.pieces C).separate ne)
      (mem_range_self z) ⟨w,injective F h⟩
  glue i p z := (injective F).eq_iff.trans ((RadialTurn.pieces C).glue i p z)
  fixed p := (side F _).trans ((RadialTurn.pieces C).fixed p)
  away i := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ h
    exact disjoint_left.mp ((RadialTurn.pieces C).away i) (mem_range_self z) ((side F _).mp h)
  product z hz := original F C sm z (by
    rintro i w rfl
    exact hz (mem_iUnion.mpr ⟨i,w,rfl⟩))
  zero y := by
    rw [Function.comp_apply,(RadialTurn.pieces C).zero]
    exact ends_fixed F (Or.inl (Or.inr (C.H.image ▸ mem_range_self y)))
  one y := by
    rw [Function.comp_apply,(RadialTurn.pieces C).one]
    exact ends_fixed F (Or.inl (Or.inl ⟨y.val,rfl⟩))
  free i w := by
    rw [Function.comp_apply,(RadialTurn.pieces C).free]
    exact ends_fixed F (Or.inl (Or.inl ⟨_,rfl⟩))

include sm in
lemma exterior (x : ↥T.keptSet) (hx : x.val ∈ E.outside) (t : I) :
    (pieces F C sm).cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t) := by
  change combine F (RadialTurn.cyl C _) = _
  rw [RadialTurn.keep]
  exact ends_fixed F (Or.inr ⟨_,hx,rfl⟩)

include sm in
lemma sweeps (i) : Pieces.sweep C (pieces F C sm) E i = E.block i := by
  calc
    _ = combine F '' Pieces.sweep C (RadialTurn.pieces C) E i := by
      rw [Pieces.sweep,Pieces.sweep,image_union,image_image,← range_comp]
      rfl
    _ = _ := by rw [RadialTurn.sweep,image_block]

include sm in
lemma disk_eq (i) : (pieces F C sm).disk i = (F i).map ∘ (RadialTurn.pieces C).disk i :=
  funext fun z => on_block F (disk_inside C i z)

open Surgery.TraceCharts

/-- It suffices to build a signed band in a single block. -/
def WallBand (i : Fin m) (G : Correction E i) (w : Wall q k) : Prop :=
  ∃ (U : Set (Wall q k)) (r : ℝ), IsOpen U ∧ w ∈ U ∧ 0 < r ∧
    U ⊆ {z | ‖z.2.val‖ < 1} ∧
    ∃ (j : HandleData.Band U r → X) (l : U × Half r → C.H.M.X × I)
      (h : U × Half r → Handle q k),
      openProduct (bandPlots U r) (tests A) j ∧
      openProduct (halfPlots U r) (RadialTurn.pieces C).reverse.cylPlots l ∧
      openProduct (halfPlots U r) (handlePlots q k) h ∧
      (∀ p, p.2.val = 0 → l p = (C.H.insert i p.1.val,1) ∧ h p = wall p.1.val) ∧
      (∀ p, (l p).1 ∈ range (C.H.insert i)) ∧
      ∀ p t, p.2.val = t.val → j (p.1,t) = G.map ((RadialTurn.pieces C).cyl (l p)) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = G.map ((RadialTurn.pieces C).disk i (h p))

include sm in
lemma signed {i w} (a : WallBand C i (F i) w) : (pieces F C sm).reverse.signedWall i w := by
  obtain ⟨U,r,o,hw,hr,sub,j,l,h,oj,ol,oh,z,incl,b⟩ := a
  refine ⟨U,r,o,hw,hr,sub,j,l,h,oj,ol,oh,z,?_⟩
  intro p t ht
  obtain ⟨hl,hh⟩ := b p t ht
  refine ⟨hl.trans (on_block F (cyl_inside C (l p) i (Or.inl (incl p)))).symm,?_⟩
  intro s hs
  exact (hh s hs).trans (on_block F (disk_inside C i _)).symm

end Correction

namespace RimPlane
open Surgery.TraceCharts
open private narrowPolar narrow_strip from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleCollars

variable {C : AttachmentCharts T} {i : Fin m} {r s : ℝ}

def Upper.restrict (B : Upper C i r) (h : s ≤ r) : Upper C i s := by
  let e : Both s → Both r := Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h)
  let v : PolarStrip q k s → PolarStrip q k r := Prod.map id (Prod.map id e)
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  refine ⟨B.map ∘ v,⟨B.product.1.comp (IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.id.prodMap oe)),?_⟩,fun p => B.side _,fun p => B.center (v p)⟩
  intro z n D f x _
  exact B.product.2 _ n D (v ∘ f) x rfl

def Coordinates.restrict (D : Coordinates C) (hs : 0 < s) (h : s ≤ D.radius) :
    Coordinates C where
  radius := s
  pos := hs
  depth := by linarith [D.depth]
  near p hp := D.near p (by linarith)
  incoming j := narrowPolar (D.incoming j) (by linarith)
  outgoing j := narrowPolar (D.outgoing j) h

lemma Coordinates.restrict_aligned (D : Coordinates C) {B : Upper C i D.radius}
    (ha : D.Aligned B) (hs : 0 < s) (h : s ≤ D.radius) :
    (D.restrict hs h).Aligned (B.restrict h) := by
  intro p hp t ht
  let e : Both s → Both D.radius := Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h)
  have H : 2*s ≤ 2*D.radius := by linarith
  let u : Both (2*s) → Both (2*D.radius) := Set.inclusion (Ioo_subset_Ioo (neg_le_neg H) H)
  exact ha (p.1,p.2.1,e p.2.2) hp (u t) ht

theorem supported (C : AttachmentCharts T) (E : T.Enlargement) (hk : 0 < k) (hq : 0 < q)
    (ε : ℝ) (he : 0 < ε) :
    ∃ D : Coordinates C, D.radius < ε ∧ ∃ B : ∀ i, Upper C i D.radius,
      (∀ i, D.Aligned (B i)) ∧
      ∀ i p, (D.incoming i).map p ∈ interior (E.footprint i) := by
  obtain ⟨D,lt,B,ha⟩ := aligned_coordinates C hk hq ε he
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, ∀ p : PolarStrip k q (2*D.radius),
      |p.2.2.val| < 2*s → (D.incoming i).map p ∈ interior (E.footprint i) := by
    apply eventually_all.mpr
    intro i
    let g : Strip k q (2*D.radius) → T.N.X := (D.incoming i).map ∘ flipStrip
    obtain ⟨a,pa,sub⟩ := narrow_strip (show 0 < 2*D.radius by linarith [D.pos])
      (g ⁻¹' interior (E.footprint i))
      (isOpen_interior.preimage ((D.incoming i).product.1.continuous.comp flipStrip.continuous))
      (by
        intro p hp
        apply Widen.foot_inside E i
        exact ⟨rim p.1.swap,((D.incoming i).radial (flipStrip p) _ (by
          change p.1.1.val = (1 - -p.2.val) • p.1.1.val
          simp [hp])).symm⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos pa))] with s hs
    intro p hp
    have h : |(flipStrip.symm p).2.val| < a := by
      change |-p.2.2.val| < a
      rw [abs_neg]
      linarith [show s < a/2 from hs]
    have b := sub (flipStrip.symm p) h
    change (D.incoming i).map (flipStrip (flipStrip.symm p)) ∈ interior (E.footprint i) at b
    rwa [Homeomorph.apply_symm_apply] at b
  have ltD : ∀ᶠ s in 𝓝[>] (0:ℝ), s < D.radius := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)
  obtain ⟨s,hs,h,ok⟩ := (eventually_mem_nhdsWithin.and (ltD.and small)).exists
  refine ⟨D.restrict hs h.le,h.trans lt,fun i => (B i).restrict h.le,
    fun i => D.restrict_aligned (ha i) hs h.le,?_⟩
  intro i p
  have H : 2*s ≤ 2*D.radius := by linarith
  let e : Both (2*s) → Both (2*D.radius) := Set.inclusion (Ioo_subset_Ioo (neg_le_neg H) H)
  exact ok i (p.1,p.2.1,e p.2.2) (abs_lt.mpr p.2.2.property)

lemma left_inside [T2Space X] (E : T.Enlargement) (D : Coordinates C)
    {B : Upper C i D.radius} (ha : D.Aligned B)
    (hs : ∀ p, (D.incoming i).map p ∈ interior (E.footprint i))
    (p : Rim q k × leftHalf D.radius) :
    (RadialTurn.pieces C).cyl (B.leftMap D.small p) ∈ E.block i := by
  apply Correction.cyl_inside
  let u := (leftSplit p).1
  rcases le_total 0 u.2.2.val with h|h
  · exact Or.inl ((B.side u).mpr h)
  let t : Both (2*D.radius) := ⟨u.2.2.val,by linarith [u.2.2.property.1,D.pos],
    by linarith [u.2.2.property.2,D.pos]⟩
  obtain ⟨x,e,hx⟩ := ha u h t rfl
  exact Or.inr ⟨x,show x.val ∈ E.footprint i by rw [hx]; exact interior_subset (hs _),e.symm⟩

end RimPlane

namespace Correction
open RimPlane Surgery.TraceCharts
variable [T2Space X] {C : AttachmentCharts T} {E : T.Enlargement}
    {i : Fin m}

/-- Local requirements only on the two open halves of the normal plane.
The three boundary rays follow from the gluing and end equations. -/
structure Compatible (D : Coordinates C) (B : Upper C i D.radius)
    (G : Correction E i) : Prop where
  cyl : CylinderSmooth C i G
  disk : ∀ p, p ∉ range wall → matchesAt (handlePlots q k) (tests A)
    (G.map ∘ (RadialTurn.pieces C).disk i) p
  band : ∀ z, ‖z.2.val‖ < 1 → WallBand C i G z
  left : ∀ p : Rim q k × leftHalf D.radius, 0 < p.2.val.1 →
    G.map ((RadialTurn.pieces C).cyl (B.leftMap D.small p)) =
      D.frame.patchMap i (p.1, change _ (il p.2))
  right : ∀ p : Rim q k × quadrant D.radius, 0 < p.2.val.2 →
    G.map ((RadialTurn.pieces C).disk i (B.rightMap D.small p)) =
      D.frame.patchMap i (p.1, change _ (ir p.2))

variable (D : Coordinates C) (B : ∀ i, Upper C i D.radius)
  (F : ∀ i, Correction E i) (ok : ∀ i, Compatible D (B i) (F i))

def fit (ha : D.Aligned (B i))
    (hs : ∀ p, (D.incoming i).map p ∈ interior (E.footprint i))
    (ok : ∀ i, Compatible D (B i) (F i)) :
    D.frame.Fit (pieces F C (fun j => (ok j).cyl)) i := by
  let P := pieces F C (fun j => (ok j).cyl)
  have right (p : Rim q k × quadrant D.radius) :
      P.disk i ((B i).rightMap D.small p) = D.frame.patchMap i (p.1,change _ (ir p.2)) := by
    rcases p.2.property.2.2.eq_or_lt with e|h
    · exact D.free_agreement P (B i) p e.symm
    exact (on_block F (disk_inside C i _)).trans ((ok i).right p h)
  refine D.fit P (B i) ?_ right
  intro p
  rcases p.2.property.2.eq_or_lt with e|h
  · rcases le_total p.2.val.2 0 with le|le
    · exact D.kept_agreement P (B i) ha p e.symm le
    let z : Rim q k × quadrant D.radius := (p.1,⟨p.2.val,p.2.property.1,e.ge,le⟩)
    exact ((B i).overlap D.small P z p rfl rfl).trans (right z)
  exact (on_block F (left_inside E D ha hs p)).trans ((ok i).left p h)

include ok in
theorem rounded_sweeps [CompactSpace X] (sub : ∀ i, E.footprint i ⊆ C.tube i)
    (ha : ∀ i, D.Aligned (B i))
    (hs : ∀ i p, (D.incoming i).map p ∈ interior (E.footprint i)) :
    RoundedSweeps C E := by
  let sm := fun i => (ok i).cyl
  obtain ⟨R⟩ := splitting_of_fit C E (pieces F C sm) (exterior F C sm) (sweeps F C sm)
    D.frame (fun i => fit D B F (ha i) (hs i) ok) (original F C sm)
    (by
      intro i p hp
      rw [disk_eq F C sm i]
      exact (ok i).disk p hp)
    (fun i z h => signed F C sm ((ok i).band z h))
  have reg := Pieces.region_of_sweeps C R.P E R.exterior R.blocks
  exact ⟨R.P,R.exterior,R.blocks,Pieces.rounded C R.P E sub R.exterior reg R.hr R.B R.D
    R.orig R.added R.glue R.loc R.sep⟩

end Correction
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Set Filter
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Correction
variable (E : T.Enlargement) (i : Fin m)

/-- Closed complement of the part where a change can be supported. -/
def rest : Set X :=
  T.cyl '' {p | p.1 ∉ interior (E.footprint i)} ∪
    ⋃ j : {j // j ≠ i}, range (T.disk j.val)

lemma rest_closed : IsClosed (rest E i) := by
  let := T.compact
  have cl : IsClosed {p : T.N.X × I | p.1 ∉ interior (E.footprint i)} :=
    isOpen_interior.isClosed_compl.preimage continuous_fst
  exact (cl.isCompact.image T.cylinder.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (T.disks j.val).continuous).isClosed)

omit [T2Space X] in
lemma cover : T.region ⊆ E.block i ∪ rest E i := by
  rintro _ (⟨p,rfl⟩|h)
  · by_cases hp : p.1 ∈ interior (E.footprint i)
    · exact Or.inl (Or.inl ⟨p,show p.1 ∈ E.footprint i from interior_subset hp,rfl⟩)
    exact Or.inr (Or.inl ⟨p,hp,rfl⟩)
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  by_cases eq : j = i
  · subst j
    exact Or.inl (Or.inr hj)
  exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩))

omit [T2Space X] in
lemma meet_rest : E.block i ∩ rest E i ⊆ E.exterior := by
  rintro x ⟨hx,h⟩
  rcases h with ⟨p,hp,rfl⟩|h
  · have foot : p.1 ∈ E.footprint i := by
      rcases hx with ⟨v,hv,e⟩|⟨v,e⟩
      · cases T.cylinder.injective e
        exact hv
      obtain ⟨w,rfl,_⟩ := (T.glue i p v).mp e.symm
      exact Or.inl (mem_range_self _)
    refine ⟨p,?_,rfl⟩
    intro bad
    obtain ⟨j,hj⟩ := mem_iUnion.mp bad
    by_cases e : i = j
    · subst j
      exact hp hj
    exact disjoint_left.mp (E.apart e) foot (interior_subset hj)
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact (j.property (unique E (i := j.val) (Or.inr hj) hx)).elim

/-- Extension of a homeomorphism on the block relative to the two levels and
the exterior. No differentiability of the homeomorphism itself is needed. -/
def extend (e : ↥(E.block i) ≃ₜ ↥(E.block i))
    (h : ∀ x, x.val ∈ T.low ∪ T.high ∪ E.exterior → e x = x) : Correction E i := by
  let f : X → X := fun x => if hx : x ∈ E.block i then (e ⟨x,hx⟩).val else x
  have onB (x : X) (hx : x ∈ E.block i) : f x = (e ⟨x,hx⟩).val := by
    simp [f,hx]
  have offB (x : X) (hx : x ∉ E.block i) : f x = x := by simp [f,hx]
  have ends (x) (hx : x ∈ T.low ∪ T.high ∪ E.exterior) : f x = x := by
    by_cases b : x ∈ E.block i
    · rw [onB x b,h _ hx]
    exact offB x b
  have mem (x) (hx : x ∈ E.block i) : f x ∈ E.block i := by
    rw [onB x hx]
    exact Subtype.property _
  refine ⟨f,?_,?_,?_,offB,ends⟩
  · apply ContinuousOn.mono _ (cover E i)
    rw [continuousOn_union_iff_of_isClosed (closed E i) (rest_closed E i)]
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      have eq : (E.block i).domRestrict f = Subtype.val ∘ e := funext fun x => onB _ x.property
      rw [eq]
      exact continuous_subtype_val.comp e.continuous
    apply continuousOn_id.congr
    intro x hx
    by_cases b : x ∈ E.block i
    · exact ends x (Or.inr (meet_rest E i ⟨b,hx⟩))
    exact offB x b
  · intro x y a
    by_cases b : x ∈ E.block i <;> by_cases c : y ∈ E.block i
    · rw [onB _ b,onB _ c] at a
      exact congrArg Subtype.val (e.injective (Subtype.ext a))
    · rw [offB _ c] at a
      exact (c (a ▸ mem x b)).elim
    · rw [offB _ b] at a
      exact (b (a.symm ▸ mem y c)).elim
    rwa [offB _ b,offB _ c] at a
  · refine Subset.antisymm (image_subset_iff.mpr fun x hx => mem x hx) ?_
    intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(onB _ x.property).trans (congrArg Subtype.val hx)⟩

end Correction
namespace RimPlane
open Surgery.TraceCharts
variable {C : AttachmentCharts T} (D : Coordinates C) (E : T.Enlargement)

lemma patch_small_avoiding (Z : Fin m → Set X) (cl : ∀ i, IsClosed (Z i))
    (away : ∀ i, Disjoint (Z i) T.low) (i : Fin m) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (hs : 0 < s) (h : s ≤ D.radius)
      (p : Rim q k × domain s), (D.restrict hs h).frame.patchMap i p ∈ E.block i ∧
        (D.restrict hs h).frame.patchMap i p ∉ Correction.rest E i ∪ Z i := by
  let g : Rim q k × (Both (2*D.radius) × I) → X :=
    fun p => C.start.map (bottomEquiv C ((D.frame.seams i).map (p.1,p.2.1)),p.2.2)
  have cg : Continuous g := C.start.emb.continuous.comp
    (((bottomEquiv C).continuous.comp ((D.frame.seams i).product.1.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))
  let a : Both (2*D.radius) := ⟨0,by linarith [D.pos],by linarith [D.pos]⟩
  have near (z : Rim q k) : g (z,a,0) ∉ Correction.rest E i ∪ Z i := by
    have eq : g (z,a,0) = T.cyl (T.foot i (rim z.swap),0) := by
      unfold g
      rw [C.start.zero,(D.frame.seams i).center (z,a) rfl]
      rfl
    rw [eq]
    refine fun h => Or.elim h ?_ (fun hz => disjoint_left.mp (away i) hz (mem_range_self _))
    rintro (⟨v,hv,ev⟩|h)
    · cases T.cylinder.injective ev
      exact hv (Widen.foot_inside E i (mem_range_self _))
    obtain ⟨j,w,e⟩ := mem_iUnion.mp h
    obtain ⟨u,hu,_⟩ := (T.glue j.val _ _).mp e.symm
    exact zero_ne_one (congrArg Prod.snd hu)
  obtain ⟨V,W,_,ow,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim q k)) (isCompact_singleton (x := (a,(0:I))))
    (((Correction.rest_closed E i).union (cl i)).isOpen_compl.preimage cg) (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = (a,0) at ht
      subst t
      exact near z)
  obtain ⟨b,hb,subW⟩ := Metric.isOpen_iff.mp ow (a,0) (hw (mem_singleton _))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show 0 < b/4 by linarith))] with s small
  intro hs h p
  have side : 2*s ≤ 2*D.radius := by linarith
  let v := split side (D.restrict hs h).depth p.2
  have hvw : v ∈ W := by
    apply subW
    rw [Metric.mem_ball,Prod.dist_eq,Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
    change max (|p.2.val.1 - 0|) (|p.2.val.2 - 0|) < b
    rw [sub_zero,sub_zero,abs_of_nonneg (show 0 ≤ p.2.val.2 from p.2.property.2)]
    have sm : s < b/4 := small
    exact max_lt (by linarith [(bounds p.2).1]) (by linarith [(bounds p.2).2])
  have outside : (D.restrict hs h).frame.patchMap i p ∉ Correction.rest E i ∪ Z i :=
    sub (show (p.1,v) ∈ V ×ˢ W from ⟨hv (mem_univ _),hvw⟩)
  exact ⟨(Correction.cover E i (C.bottom.2.2.1 ⟨_,rfl⟩)).resolve_right (fun h => outside (Or.inl h)),outside⟩


theorem supported_patches_avoiding (C : AttachmentCharts T) (E : T.Enlargement)
    (Z : Fin m → Set X) (cl : ∀ i, IsClosed (Z i)) (away : ∀ i, Disjoint (Z i) T.low)
    (hk : 0 < k) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∃ D : Coordinates C, D.radius < ε ∧ ∃ B : ∀ i, Upper C i D.radius,
      (∀ i, D.Aligned (B i)) ∧
      (∀ i p, (D.incoming i).map p ∈ interior (E.footprint i)) ∧
      ∀ i p, D.frame.patchMap i p ∈ E.block i ∧
        D.frame.patchMap i p ∉ Correction.rest E i ∪ Z i := by
  obtain ⟨D,lt,B,ha,hs⟩ := supported C E hk hq ε he
  have ltD : ∀ᶠ s in 𝓝[>] (0:ℝ), s < D.radius := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)
  obtain ⟨s,pos,h,small⟩ := (eventually_mem_nhdsWithin.and
    (ltD.and (eventually_all.mpr (patch_small_avoiding D E Z cl away)))).exists
  refine ⟨D.restrict pos h.le,h.trans lt,fun i => (B i).restrict h.le,
    fun i => D.restrict_aligned (ha i) pos h.le,?_,fun i => small i pos h.le⟩
  intro i p
  have H : 2*s ≤ 2*D.radius := by linarith
  let e : Both (2*s) → Both (2*D.radius) := Set.inclusion (Ioo_subset_Ioo (neg_le_neg H) H)
  exact hs i (p.1,p.2.1,e p.2.2)

theorem supported_patches (C : AttachmentCharts T) (E : T.Enlargement)
    (hk : 0 < k) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∃ D : Coordinates C, D.radius < ε ∧ ∃ B : ∀ i, Upper C i D.radius,
      (∀ i, D.Aligned (B i)) ∧
      (∀ i p, (D.incoming i).map p ∈ interior (E.footprint i)) ∧
      ∀ i p, D.frame.patchMap i p ∈ E.block i ∧
        D.frame.patchMap i p ∉ Correction.rest E i := by
  simpa only [union_empty] using supported_patches_avoiding C E (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_left.mpr (fun _ h => False.elim h)) hk hq ε he

end RimPlane
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open private countableUnion from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal

variable {C : AttachmentCharts T} (P : Pieces C.H) (i : Fin m)

def joinedPiece : Joined (fun z => (C.H.insert i z,(1:I))) := by
  let Z := range P.cyl ∪ range (P.disk i)
  let l : C.H.M.X × I → ↥Z := fun p => ⟨P.cyl p,Or.inl (mem_range_self _)⟩
  let r : Handle q k → ↥Z := fun p => ⟨P.disk i p,Or.inr (mem_range_self _)⟩
  have el : IsEmbedding l := .of_comp (g := Subtype.val)
    (P.cylinder.continuous.subtype_mk _) continuous_subtype_val P.cylinder
  have er : IsEmbedding r := .of_comp (g := Subtype.val)
    ((P.disks i).continuous.subtype_mk _) continuous_subtype_val (P.disks i)
  have sur : Function.Surjective (Sum.elim l r) := by
    rintro ⟨x,⟨p,rfl⟩|⟨p,rfl⟩⟩
    · exact ⟨.inl p,rfl⟩
    exact ⟨.inr p,rfl⟩
  letI := C.H.compact
  letI := C.H.M.smooth.topologicalManifold.secondCountable
  have con := Continuous.sumElim el.continuous er.continuous
  refine ⟨↥Z,sur.compactSpace con,inferInstance,countableUnion el er sur,
    l,r,el,er,?_,con.isClosedMap.isQuotientMap con sur⟩
  intro p z
  exact Subtype.ext_iff.trans ((P.glue i p z).trans (exists_congr fun w =>
    and_congr eq_comm Iff.rfl))

variable {i} {r : ℝ} (B : Upper C i r) (hr : r < 1)

/-- The unsmoothed parametrization on the whole three-quadrant neighborhood.
It is an embedding without any differentiability assumption on the raw trace. -/
theorem raw_exists (hr : r < 1) :
    ∃ f : Rim q k × angle r → X, IsEmbedding f ∧
      (∀ p, f (p.1, il p.2) = P.cyl (B.leftMap hr p)) ∧
      ∀ p, f (p.1, ir p.2) = P.disk i (B.rightMap hr p) := by
  let J := joinedPiece P i
  have pe := J.patch (Prod.map id il) (Prod.map id ir)
    (IsClosedEmbedding.id.prodMap ilClosed) (IsClosedEmbedding.id.prodMap irClosed)
    splitAngle (B.leftMap hr) (B.rightMap hr) (B.leftProd hr P).1 (B.rightProd hr).1
  have same (x : Rim q k × leftHalf r) (y : Rim q k × quadrant r)
      (e : Prod.map id il x = Prod.map id ir y) :
      J.old (B.leftMap hr x) = J.block (B.rightMap hr y) :=
    Subtype.ext (B.overlap hr P y x (congrArg Prod.fst e.symm)
      (congrArg (fun z => z.2.val) e.symm))
  have sl (x) (z : Wall q k) (e : B.leftMap hr x = (C.H.insert i z,1)) :
      ∃ y, Prod.map id il x = Prod.map id ir y ∧ B.rightMap hr y = wall z := by
    have h : 1-x.2.val.1 = 1 := congrArg (fun z => z.2.val) e
    have a : x.2.val.1 = 0 := by linarith
    have b : 0 ≤ x.2.val.2 :=
      (B.side (leftSplit x).1).mp ⟨z,congrArg Prod.fst e.symm⟩
    let y : Rim q k × quadrant r := (x.1,⟨x.2.val,x.2.property.1,a.le,b⟩)
    refine ⟨y,rfl,(P.disks i).injective ?_⟩
    rw [← B.overlap hr P y x rfl rfl,e]
    exact (P.glue i _ _).mpr ⟨z,rfl,rfl⟩
  have sr (y) (z : Wall q k) (e : B.rightMap hr y = wall z) :
      ∃ x, Prod.map id il x = Prod.map id ir y ∧ B.leftMap hr x = (C.H.insert i z,1) := by
    have a := (B.onWall hr y).mp ⟨z,e.symm⟩
    let x : Rim q k × leftHalf r := (y.1,⟨y.2.val,y.2.property.1,a.ge⟩)
    refine ⟨x,rfl,P.cylinder.injective ?_⟩
    rw [B.overlap hr P y x rfl rfl,e]
    exact ((P.glue i _ _).mpr ⟨z,rfl,rfl⟩).symm
  obtain ⟨f,ef,l,u⟩ := pe same sl sr
  let v : J.Z → X := Subtype.val
  have ev : IsEmbedding v := IsEmbedding.subtypeVal
  exact ⟨v ∘ f,ev.comp ef.isEmbedding,fun p => congrArg v (l p),fun p => congrArg v (u p)⟩


def raw (hr : r < 1) := (raw_exists P B hr).choose

lemma raw_emb (hr : r < 1) : IsEmbedding (raw P B hr) :=
  (raw_exists P B hr).choose_spec.1

lemma raw_left (hr : r < 1) (p : Rim q k × leftHalf r) :
    raw P B hr (p.1,il p.2) = P.cyl (B.leftMap hr p) :=
  (raw_exists P B hr).choose_spec.2.1 p

lemma raw_right (hr : r < 1) (p : Rim q k × quadrant r) :
    raw P B hr (p.1,ir p.2) = P.disk i (B.rightMap hr p) :=
  (raw_exists P B hr).choose_spec.2.2 p

namespace Coordinates
variable (D : Coordinates C) (U : Upper C i D.radius)

def localChange : ↥(range (raw P U D.small)) ≃ₜ ↥(range (D.frame.patchMap i)) :=
  (raw_emb P U D.small).toHomeomorph.symm.trans
    (((Homeomorph.refl _).prodCongr (change D.radius)).trans
      (target_emb C (D.frame.seams i) D.frame.side D.frame.depth).toHomeomorph)

lemma localChange_apply (p : Rim q k × angle D.radius) :
    (D.localChange P U ⟨raw P U D.small p,mem_range_self p⟩).val =
      D.frame.patchMap i (p.1,change _ p.2) := by
  have e := (raw_emb P U D.small).toHomeomorph.symm_apply_apply p
  change D.frame.patchMap i (((Homeomorph.refl _).prodCongr (change D.radius))
    ((raw_emb P U D.small).toHomeomorph.symm
      ((raw_emb P U D.small).toHomeomorph p))) = _
  rw [e]
  rfl

lemma raw_in_block (E : T.Enlargement) (ha : D.Aligned U)
    (hs : ∀ p, (D.incoming i).map p ∈ interior (E.footprint i)) :
    range (raw (RadialTurn.pieces C) U D.small) ⊆ E.block i := by
  rintro _ ⟨p,rfl⟩
  rcases splitAngle p with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · rw [show Prod.map id il z = (z.1,il z.2) from rfl,raw_left]
    exact left_inside E D ha hs z
  rw [show Prod.map id ir z = (z.1,ir z.2) from rfl,raw_right]
  exact Correction.disk_inside C i _

lemma fixed_edge (ha : D.Aligned U) (p : Rim q k × angle D.radius)
    (h : (p.2.val.1 = 0 ∧ p.2.val.2 ≤ 0) ∨ (p.2.val.1 ≤ 0 ∧ p.2.val.2 = 0)) :
    (D.localChange P U ⟨raw P U D.small p,mem_range_self p⟩).val = raw P U D.small p := by
  rw [localChange_apply]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · let z : Rim q k × leftHalf D.radius := (p.1,⟨p.2.val,p.2.property.1,a.ge⟩)
    exact ((raw_left P U D.small z).trans (D.kept_agreement P U ha z a b)).symm
  let z : Rim q k × quadrant D.radius := (p.1,⟨p.2.val,p.2.property.1,a,b.ge⟩)
  exact ((raw_right P U D.small z).trans (D.free_agreement P U z b)).symm

/-- A block extension of the specified local homeomorphism automatically
obeys the two parametrized rim equations. -/
theorem compatible_of_extension {E : T.Enlargement} (G : Correction E i)
    (ext : ∀ x, G.map x.val = (D.localChange (RadialTurn.pieces C) U x).val)
    (cyl : Correction.CylinderSmooth C i G)
    (disk : ∀ p, p ∉ range wall → matchesAt (handlePlots q k) (tests A)
      (G.map ∘ (RadialTurn.pieces C).disk i) p)
    (band : ∀ z, ‖z.2.val‖ < 1 → Correction.WallBand C i G z) :
    Correction.Compatible D U G := by
  let R := RadialTurn.pieces C
  have eq (p) : G.map (raw R U D.small p) = D.frame.patchMap i (p.1,change _ p.2) :=
    (ext ⟨_,mem_range_self p⟩).trans (D.localChange_apply R U p)
  refine ⟨cyl,disk,band,?_,?_⟩
  · intro p _
    rw [← raw_left R U D.small p]
    exact eq _
  intro p _
  rw [← raw_right R U D.small p]
  exact eq _

end Coordinates
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m} {r : ℝ}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma good_flatten {n : ℕ} {s : Set (Euclidean n)} (x : s) (f : s → Plane)
    (h : f x ≠ 0) : Good x f ↔ Good x (flatten ∘ f) := by
  have o : IsOpen ({0}ᶜ : Set Plane) := isClosed_singleton.isOpen_compl
  have z : flatten 0 = 0 := by simp [flatten]
  have nz : flatten (f x) ≠ 0 := by
    intro e
    exact h (Function.LeftInverse.injective restore_flatten (e.trans z.symm))
  have a : ContDiffOn ℝ ∞ flatten {0}ᶜ := fun p hp => (regular p hp).contDiffWithinAt
  have b : ContDiffOn ℝ ∞ restore {0}ᶜ := fun p hp => (inverse_regular p hp).contDiffWithinAt
  refine ⟨fun hf => Radial.ambient_comp (i := id) hf o h a,fun hf => ?_⟩
  have k : Good x (restore ∘ (flatten ∘ f)) := Radial.ambient_comp (i := id) hf o nz b
  simpa only [Function.comp_def,restore_flatten] using k

namespace Coordinates
variable (D : Coordinates C)

def bent (i : Fin m) (p : Rim q k × angle D.radius) : X :=
  D.frame.patchMap i (p.1,change D.radius p.2)

lemma bent_emb (i : Fin m) : IsEmbedding (D.bent i) :=
  (target_emb C (D.frame.seams i) D.frame.side D.frame.depth).comp
    ((Homeomorph.refl _).prodCongr (change D.radius)).isEmbedding

lemma bent_plot (p : Rim q k × angle D.radius) (h : p.2.val ≠ 0) :
    matchesAt (seamPlots q k _) (tests A) (D.bent i) p := by
  intro n s f x hx
  let g := fun y => ((f y).1,change D.radius (f y).2)
  refine Iff.trans ?_ (target_product C (D.frame.seams i) D.frame.side D.frame.depth
    (g x) n s g x rfl)
  refine (goodSeam (x := x) f).trans (Iff.trans ?_ (goodSeam (x := x) g).symm)
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← goodPair,← goodPair]
  exact good_flatten x (fun y => (f y).2.val) (by rw [hx]; exact h)

variable [T2Space X] (U : Upper C i D.radius) (G : Correction E i)

def Extends : Prop :=
  ∀ x, G.map x.val = (D.localChange (RadialTurn.pieces C) U x).val

lemma Extends.raw_eq {D : Coordinates C} {U : Upper C i D.radius} {G : Correction E i}
    (ext : D.Extends U G) (p) :
    G.map (raw (RadialTurn.pieces C) U D.small p) = D.bent i p :=
  (ext ⟨_,mem_range_self p⟩).trans (D.localChange_apply _ U p)

lemma left_eq (ext : D.Extends U G) (p : Rim q k × leftHalf D.radius) :
    G.map ((RadialTurn.pieces C).cyl (U.leftMap D.small p)) = D.bent i (p.1,il p.2) := by
  rw [← raw_left _ U D.small p,ext.raw_eq]

lemma right_eq (ext : D.Extends U G) (p : Rim q k × quadrant D.radius) :
    G.map ((RadialTurn.pieces C).disk i (U.rightMap D.small p)) = D.bent i (p.1,ir p.2) := by
  rw [← raw_right _ U D.small p,ext.raw_eq]

open JointTopology.RelativeTrace
open private handleCont handleLocal from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

lemma right_plot (ext : D.Extends U G) (p : Rim q k × quadrant D.radius) (h : p.2.val ≠ 0) :
    matchesAt (handlePlots q k) (tests A) (G.map ∘ (RadialTurn.pieces C).disk i)
      (U.rightMap D.small p) := by
  have em : IsEmbedding (G.map ∘ (RadialTurn.pieces C).disk i) :=
    ((G.cont.comp_continuous ((RadialTurn.pieces C).disks i).continuous
      (fun z => Block.block_in E i (Correction.disk_inside C i z))).isClosedEmbedding
        (G.inj.comp ((RadialTurn.pieces C).disks i).injective)).isEmbedding
  have prod := U.rightProd D.small
  apply throughPatch prod.1.isEmbedding prod.2 em handleLocal handleCont p
    (prod.1.isOpen_range.mem_nhds (mem_range_self p))
  rw [show (G.map ∘ (RadialTurn.pieces C).disk i) ∘ U.rightMap D.small =
    D.bent i ∘ Prod.map id ir from funext (D.right_eq U G ext)]
  intro n s f x hx
  exact D.bent_plot (i := i) (p.1,ir p.2) h n s (Prod.map id ir ∘ f) x
    (congrArg (Prod.map id ir) hx)

lemma left_plot (ext : D.Extends U G) (p : Rim q k × leftHalf D.radius) (h : p.2.val ≠ 0) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) (U.leftMap D.small p) := by
  let P := RadialTurn.pieces C
  let := C.H.compact
  have sub : range P.cyl ⊆ T.region := by
    rw [← RadialTurn.region C E]
    exact subset_union_left
  have em : IsEmbedding (G.map ∘ P.cyl) :=
    ((G.cont.comp_continuous P.cylinder.continuous
      (fun y => sub (mem_range_self y))).isClosedEmbedding (G.inj.comp P.cylinder.injective)).isEmbedding
  have prod := U.leftProd D.small P
  apply throughPatch prod.1.isEmbedding prod.2 em _ _ p
    (prod.1.isOpen_range.mem_nhds (mem_range_self p))
  · erw [show (G.map ∘ P.cyl) ∘ U.leftMap D.small =
      D.bent i ∘ Prod.map id il from funext (D.left_eq U G ext)]
    intro n s f x hx
    exact D.bent_plot (i := i) (p.1,il p.2) h n s (Prod.map id il ∘ f) x
      (congrArg (Prod.map id il) hx)
  · intro n s f g x e
    have a := e.fun_comp Prod.fst
    have b := (e.fun_comp Prod.snd).fun_comp Subtype.val
    refine and_congr ⟨fun h => CollarComparison.charts_congr h a,
      fun h => CollarComparison.charts_congr h a.symm⟩ ?_
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => b.congr_right
  · intro n s f x hf
    exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont hf.2))

end Coordinates

namespace Upper
variable (U : Upper C i r)

def inner : Set (Wall q k) := range U.face ∩ {w | ‖w.2.val‖ < 1}

lemma inner_open : IsOpen U.inner := U.faceProd.1.isOpen_range.inter
  (isOpen_lt (by fun_prop) continuous_const)

def recover (w : ↥U.inner) : Side q k r := w.property.1.choose

lemma recover_eq (w : ↥U.inner) : U.face (U.recover w) = w.val := w.property.1.choose_spec

lemma recover_pos (w : ↥U.inner) : 0 < (U.recover w).2.2.val := by
  refine lt_of_le_of_ne (U.recover w).2.2.property.1 ?_
  intro h
  have e := (U.face_edge _).mpr h.symm
  rw [U.recover_eq] at e
  exact (show ‖w.val.2.val‖ < 1 from w.property.2).ne e

lemma recover_emb : IsEmbedding U.recover := by
  apply U.faceProd.1.isEmbedding.of_comp_iff.mp
  rw [show U.face ∘ U.recover = Subtype.val from funext U.recover_eq]
  exact IsEmbedding.subtypeVal

def bandCoord (p : HandleData.Band U.inner r) : Rim q k × angle r :=
  let z := U.recover p.1
  ((z.1,z.2.1),⟨(p.2.val,z.2.2.val),⟨abs_lt.mpr p.2.property,
    by rw [abs_of_nonneg z.2.2.property.1]; exact z.2.2.property.2⟩,Or.inr z.2.2.property.1⟩)

lemma bandCoord_emb : IsEmbedding U.bandCoord := by
  let j : Rim q k × angle r → (HandleData.Sphere q × HandleData.Sphere k × ℝ) × ℝ :=
    fun p => ((p.1.1,p.1.2,p.2.val.2),p.2.val.1)
  have cr := U.recover_emb.continuous
  have ct : Continuous (fun p : HandleData.Band U.inner r => U.recover p.1) := cr.comp continuous_fst
  have cb : Continuous U.bandCoord := (ct.fst.prodMk ct.snd.fst).prodMk
    (((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp ct.snd.snd)).subtype_mk _)
  apply IsEmbedding.of_comp (g := j) cb (by unfold j; fun_prop)
  exact ((IsEmbedding.id.prodMap (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).comp
    U.recover_emb).prodMap IsEmbedding.subtypeVal

lemma bandCoord_open : IsOpenEmbedding U.bandCoord := by
  refine ⟨U.bandCoord_emb,?_⟩
  have ran : range U.bandCoord = {p | 0 < p.2.val.2} := by
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      exact U.recover_pos v.1
    intro h
    change 0 < p.2.val.2 at h
    let z : Side q k r := (p.1.1,p.1.2,⟨p.2.val.2,h.le,(abs_lt.mp p.2.property.1.2).2⟩)
    have lt : ‖(U.face z).2.val‖ < 1 :=
      lt_of_le_of_ne (U.face z).2.property (fun e => h.ne' ((U.face_edge z).mp e))
    let w : ↥U.inner := ⟨U.face z,mem_range_self _,lt⟩
    have e : U.recover w = z := U.faceProd.1.injective (U.recover_eq w)
    refine ⟨(w,⟨p.2.val.1,abs_lt.mp p.2.property.1.1⟩),?_⟩
    simp only [bandCoord,e]
    rfl
  rw [ran]
  exact isOpen_lt continuous_const (by fun_prop)

lemma bandCoord_plot (p) : matchesAt (bandPlots U.inner r) (seamPlots q k _) U.bandCoord p := by
  intro n s f x _
  let u := fun y => U.recover (f y).1
  have eq := U.faceProd.2 (u x) n s u x rfl
  rw [show U.face ∘ u = (fun y => (f y).1.val) from funext fun _ => U.recover_eq _] at eq
  change Good x (fun y => ((u y).1.val,(u y).2.1.val,(u y).2.2.val)) ↔
    Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val)) at eq
  change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
    Good x (fun y => ((u y).1.val,(u y).2.1.val,((f y).2.val,(u y).2.2.val)))
  simp only [goodPair] at eq ⊢
  tauto

end Upper

namespace Coordinates
variable [T2Space X] (D : Coordinates C) (U : Upper C i D.radius) (G : Correction E i)

lemma raw_not_high (P : Pieces C.H) (p : Rim q k × angle D.radius) :
    raw P U D.small p ∉ T.high := by
  rw [← P.low]
  rintro ⟨x,e⟩
  rcases splitAngle p with ⟨l,rfl⟩|⟨v,rfl⟩
  · change P.cyl (x,0) = raw P U D.small (l.1,il l.2) at e
    rw [raw_left] at e
    have h : (0:ℝ) = 1-l.2.val.1 := congrArg (fun z => z.2.val) (P.cylinder.injective e)
    linarith [D.small,(abs_lt.mp l.2.property.1.1).2]
  change P.cyl (x,0) = raw P U D.small (v.1,ir v.2) at e
  rw [raw_right] at e
  obtain ⟨z,h,_⟩ := (P.glue i _ _).mp e
  exact zero_ne_one (congrArg Prod.snd h)

lemma bent_not_high (ext : D.Extends U G) (p) : D.bent i p ∉ T.high := by
  rw [← ext.raw_eq]
  intro h
  exact D.raw_not_high U _ p ((G.inj (G.ends _ (Or.inl (Or.inr h)))) ▸ h)

omit [T2Space X] in
lemma bent_not_low (p : Rim q k × angle D.radius) (h : 0 < p.2.val.2) :
    D.bent i p ∉ T.low := by
  intro bad
  have a := (target_edge C (D.frame.seams i) D.frame.side D.frame.depth
    (p.1,change _ p.2)).mp bad
  change p.2.val.1 + p.2.val.2 + Real.sqrt (p.2.val.1^2+p.2.val.2^2) = 0 at a
  have b := Real.sqrt_le_sqrt (show p.2.val.1^2 ≤ p.2.val.1^2+p.2.val.2^2 by
    linarith [sq_nonneg p.2.val.2])
  rw [Real.sqrt_sq_eq_abs] at b
  linarith [neg_le_abs p.2.val.1]

omit [T2Space X] in
lemma bent_near (p) : range (D.bent i) ∈ 𝓝[T.region] (D.bent i p) := by
  have eq : range (D.bent i) = range (D.frame.patchMap i) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,rfl⟩
    rintro ⟨⟨z,t⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (change D.radius).surjective t
    exact ⟨(z,a),rfl⟩
  rw [eq]
  exact target_neighborhood C (D.frame.seams i) D.frame.side D.frame.depth le_rfl
    D.frame.near (p.1,change _ p.2)

variable (inter : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
include inter in
lemma open_band (ext : D.Extends U G) :
    IsOpenEmbedding (D.bent i ∘ U.bandCoord) := by
  refine ⟨(D.bent_emb i).comp U.bandCoord_emb,?_⟩
  obtain ⟨V,op,e⟩ := (D.bent_emb i).isInducing.isOpen_iff.mp U.bandCoord_open.isOpen_range
  rw [range_comp,← e,image_preimage_eq_range_inter]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨p,rfl⟩,hp⟩
  have hab : p ∈ D.bent i ⁻¹' V := hp
  rw [e] at hab
  obtain ⟨v,rfl⟩ := hab
  have mem : D.bent i (U.bandCoord v) ∈ T.region := C.bottom.2.2.1 ⟨_,rfl⟩
  have h := inter _ mem (D.bent_not_low (U.bandCoord v) (U.recover_pos v.1))
    (D.bent_not_high U G ext _)
  have near := D.bent_near (i := i) (U.bandCoord v)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h)] at near
  exact inter_mem near (op.mem_nhds hp)

end Coordinates

namespace Coordinates
variable [T2Space X] (D : Coordinates C) (U : Upper C i D.radius) (G : Correction E i)

lemma band_positive (ext : D.Extends U G) (p : ↥U.inner × Half D.radius)
    (t : Both D.radius) (ht : p.2.val = t.val) :
    D.bent i (U.bandCoord (p.1,t)) =
    G.map ((RadialTurn.pieces C).cyl (C.H.insert i p.1.val,height D.small p.2)) := by
  let z := U.bandCoord (p.1,t)
  let l : Rim q k × leftHalf D.radius :=
    (z.1,⟨z.2.val,z.2.property.1,show 0 ≤ t.val from ht ▸ p.2.property.1⟩)
  have e : U.leftMap D.small l = (C.H.insert i p.1.val,height D.small p.2) := by
    apply Prod.ext
    · exact (U.face_eq (U.recover p.1)).symm.trans (congrArg (C.H.insert i) (U.recover_eq p.1))
    apply Subtype.ext
    change 1 - t.val = 1 - p.2.val
    rw [ht]
  exact (D.left_eq U G ext l).symm.trans
    (congrArg (fun u => G.map ((RadialTurn.pieces C).cyl u)) e)

lemma band_negative (ext : D.Extends U G) (p : ↥U.inner × Half D.radius)
    (t : Both D.radius) (ht : t.val = -p.2.val) :
    D.bent i (U.bandCoord (p.1,t)) =
    G.map ((RadialTurn.pieces C).disk i (diskBand D.small p)) := by
  let z := U.bandCoord (p.1,t)
  let v : Rim q k × quadrant D.radius :=
    (z.1,⟨z.2.val,z.2.property.1,show t.val ≤ 0 by rw [ht]; exact neg_nonpos.mpr p.2.property.1,
      (U.recover_pos p.1).le⟩)
  have e : U.rightMap D.small v = diskBand D.small p := by
    have eq : Prod.map U.face id (Upper.rearrange v) = (p.1.val,p.2) := by
      refine Prod.ext (U.recover_eq p.1) (Subtype.ext ?_)
      change -t.val = p.2.val
      rw [ht,neg_neg]
    exact congrArg (Upper.spread D.small) eq
  exact (D.right_eq U G ext v).symm.trans
    (congrArg (fun u => G.map ((RadialTurn.pieces C).disk i u)) e)

lemma wall_band
    (inter : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
    (ext : D.Extends U G) {w : Wall q k} (hw : w ∈ U.inner) :
    Correction.WallBand C i G w := by
  have sub : U.inner ⊆ {z | ‖z.2.val‖ < 1} := inter_subset_right
  refine ⟨U.inner,D.radius,U.inner_open,hw,D.pos,sub,D.bent i ∘ U.bandCoord,
    Prod.map (fun x : ↥U.inner => C.H.insert i x.val) (height D.small),diskBand D.small,
    ⟨D.open_band U G inter ext,?_⟩,RadialTurn.left_product C i U.inner_open sub D.small,
    diskBandProduct D.small U.inner_open,?_,fun p => ⟨p.1.val,rfl⟩,?_⟩
  · intro p n s f x hx
    have ne : (U.bandCoord p).2.val ≠ 0 := by
      intro h
      exact (U.recover_pos p.1).ne' (congrArg Prod.snd h)
    exact (U.bandCoord_plot p n s f x hx).trans
      (D.bent_plot (i := i) _ ne n s (U.bandCoord ∘ f) x (congrArg U.bandCoord hx))
  · intro p h
    constructor
    · exact Prod.ext rfl (Subtype.ext (show 1 - p.2.val = (1:ℝ) by rw [h,sub_zero]))
    exact Prod.ext (Subtype.ext (by simp [diskBand,polar,wall,h])) rfl
  intro p t ht
  exact ⟨D.band_positive U G ext p t ht,fun s hs => D.band_negative U G ext p s (by rw [ht,hs])⟩

end Coordinates

namespace Coordinates
variable [T2Space X] (D : Coordinates C) (U : Upper C i D.radius) (G : Correction E i)

/-- It remains to extend the map smoothly on the complementary closed sets.
The rim charts themselves supply both plot directions and the signed wall
bands throughout the removed neighborhoods. -/
theorem compatible_off_patch
    (inter : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
    (ext : D.Extends U G)
    (cyl : ∀ z : C.H.M.X × I, (RadialTurn.pieces C).cyl z ∈ E.block i →
      z ∉ range (U.leftMap D.small) → (∀ j w, z ≠ (C.H.insert j w,1)) →
      matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
        (G.map ∘ (RadialTurn.pieces C).cyl) z)
    (disk : ∀ p, p ∉ range (U.rightMap D.small) → p ∉ range wall →
      matchesAt (handlePlots q k) (tests A) (G.map ∘ (RadialTurn.pieces C).disk i) p)
    (band : ∀ z, z ∉ range U.face → Correction.WallBand C i G z) :
    Correction.Compatible D U G := by
  apply D.compatible_of_extension U G ext
  · intro z hz h
    by_cases he : z ∈ range (U.leftMap D.small)
    · obtain ⟨p,rfl⟩ := he
      apply D.left_plot U G ext p
      intro e
      apply h i (rim p.1)
      refine Prod.ext (U.center (leftSplit p).1 (congrArg Prod.snd e)) (Subtype.ext ?_)
      change 1 - p.2.val.1 = (1:ℝ)
      rw [e]
      norm_num
    exact cyl z hz he h
  · intro p hp
    by_cases he : p ∈ range (U.rightMap D.small)
    · obtain ⟨z,rfl⟩ := he
      exact D.right_plot U G ext z (fun e => hp ((U.onWall D.small z).mpr (congrArg Prod.fst e)))
    exact disk p he hp
  · intro w hw
    by_cases h : w ∈ range U.face
    · exact D.wall_band U G inter ext ⟨h,hw⟩
    exact band w h

omit [T2Space X] in
lemma face_covers_edge (z : Wall q k) (h : z ∉ range U.face) : ‖z.2.val‖ < 1 := by
  refine lt_of_le_of_ne z.2.property ?_
  intro e
  let v : Upper.Side q k D.radius := (z.1,⟨z.2.val,e⟩,⟨0,le_rfl,D.pos⟩)
  exact h ⟨v,U.face_zero v rfl⟩

omit [T2Space X] in
lemma face_gap : ∃ b : ℝ, b < 1 ∧ ∀ w ∉ range U.face, ‖w.2.val‖ ≤ b := by
  by_cases h : (range U.face)ᶜ.Nonempty
  · obtain ⟨w,hw,hm⟩ := U.faceProd.1.isOpen_range.isClosed_compl.isCompact.exists_isMaxOn
      h (show ContinuousOn (fun w : Wall q k => ‖w.2.val‖) _ by fun_prop)
    exact ⟨_,D.face_covers_edge U w hw,fun y hy => hm hy⟩
  exact ⟨0,zero_lt_one,fun y hy => (h ⟨y,hy⟩).elim⟩

end Coordinates
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData SmoothManifolds.CornerData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m} {r : ℝ}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- Invariance of domain in an orthant chart. -/
lemma corner_open (W : CornerManifold (d+1) X) {U : Set (V (d+1))}
    (o : IsOpen U) (f : U → X) (cf : Continuous f) (hf : Function.Injective f) :
    IsOpen (range f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,_,ha⟩ := W.maximal.1.1 (f x)
  let e : Euclidean (d+1) ≃L[ℝ] V (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let b : X → V (d+1) := fun z => e (a.2 z).val
  have cb : ContinuousOn b a.2.source :=
    e.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn a.2.continuousOn)
  have ib : InjOn b a.2.source := fun _ h _ k eq => a.2.injOn h k (Subtype.ext (e.injective eq))
  let D := Subtype.val '' (f ⁻¹' a.2.source)
  have od : IsOpen D := o.isOpenEmbedding_subtypeVal.isOpenMap _ (a.2.open_source.preimage cf)
  let l : D → U := fun z => ⟨z.val,by
    obtain ⟨y,_,ey⟩ := z.property
    rw [← ey]
    exact y.property⟩
  have hl (z : D) : f (l z) ∈ a.2.source := by
    obtain ⟨y,hy,ey⟩ := z.property
    rw [show l z = y by exact Subtype.ext ey.symm]
    exact hy
  have cg := cb.comp_continuous (cf.comp (show Continuous l from continuous_subtype_val.subtype_mk _)) hl
  have ig : Function.Injective (b ∘ f ∘ l) := by
    intro u v h
    exact Subtype.ext (congrArg (fun z : U => z.val) (hf (ib (hl u) (hl v) h)))
  have ho := (P202.InvarianceDomain.isOpenMap_injection d D od _ cg ig).isOpen_range
  have mem : b (f x) ∈ range (b ∘ f ∘ l) := ⟨⟨_,x,ha,rfl⟩,rfl⟩
  filter_upwards [(cb.continuousAt (a.2.open_source.mem_nhds ha)).preimage_mem_nhds
    (ho.mem_nhds mem),a.2.open_source.mem_nhds ha] with y hy h
  obtain ⟨z,hz⟩ := hy
  exact ⟨l z,ib (hl z) h hz⟩

lemma handle_interior (W : CornerManifold (d+1) X) (dim : q+k = d+1)
    {j : Handle q k → X} (emb : IsEmbedding j) {p : Handle q k}
    (a : ‖p.1.val‖ < 1) (b : ‖p.2.val‖ < 1) :
    j p ∈ interior (range j) := by
  let e : V (d+1) ≃L[ℝ] V q × V k :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,dim])
  let U := {x : V (d+1) | ‖(e x).1‖ < 1 ∧ ‖(e x).2‖ < 1}
  have o : IsOpen U := (isOpen_lt e.continuous.fst.norm continuous_const).inter
    (isOpen_lt e.continuous.snd.norm continuous_const)
  let g : U → Handle q k := fun x =>
    (⟨(e x.val).1,x.property.1.le⟩,⟨(e x.val).2,x.property.2.le⟩)
  have c := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ U))
  have cg : Continuous g := (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)
  have ig : Function.Injective g := by
    intro x y h
    exact Subtype.ext (e.injective (congrArg (fun z : Handle q k => (z.1.val,z.2.val)) h))
  have h := corner_open W o (j ∘ g) (emb.continuous.comp cg) (emb.injective.comp ig)
  apply interior_maximal (range_comp_subset_range g j) h
  let x := e.symm (p.1.val,p.2.val)
  have ex : e x = (p.1.val,p.2.val) := e.apply_symm_apply _
  have hx : x ∈ U := by
    change ‖(e x).1‖ < 1 ∧ ‖(e x).2‖ < 1
    rw [ex]
    exact ⟨a,b⟩
  exact ⟨⟨x,hx⟩,congrArg j (Prod.ext (Subtype.ext (congrArg Prod.fst ex))
    (Subtype.ext (congrArg Prod.snd ex)))⟩

namespace Correction
variable [T2Space X] (G : Correction E i)
open RadialTurn

/-- The whole reparametrized handle, including the part swept along the
cylinder. The two halves meet at first radius one half. -/
def whole : Handle q k → X := G.map ∘ RadialTurn.block T i

lemma whole_emb : IsEmbedding G.whole := by
  have sub : range (RadialTurn.block T i) ⊆ T.region := by
    rw [block_range]
    rintro _ (⟨p,_,rfl⟩|h)
    · exact Or.inl (mem_range_self _)
    exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  exact ((G.cont.comp_continuous (block_emb T i).continuous
    (fun z => sub (mem_range_self z))).isClosedEmbedding (G.inj.comp (block_emb T i).injective)).isEmbedding

lemma whole_outer (C : AttachmentCharts T) (w : Wall q k) (t : I) :
    G.whole (outerDisk (w,t)) = G.map ((RadialTurn.pieces C).cyl (C.H.insert i w,t)) :=
  congrArg G.map (RadialTurn.insert C i w t).symm

lemma whole_inner (C : AttachmentCharts T) (p : Handle q k) :
    G.whole (innerDisk p) = G.map ((RadialTurn.pieces C).disk i p) := rfl

variable {U : Set (Wall q k)}

def across (U : Set (Wall q k)) (hr : r ≤ 1/2) : HandleData.Band U r → Handle q k :=
  Prod.swap ∘ RadialTurn.strip U hr

lemma across_product (ho : IsOpen U) (hr : r ≤ 1/2) :
    openProduct (bandPlots U r) (handlePlots q k) (across U hr) := by
  have op := strip_product ho hr
  refine ⟨(Homeomorph.prodComm _ _).isOpenEmbedding.comp op.1,?_⟩
  intro p n s f x e
  refine (op.2 p n s f x e).trans ?_
  let z := RadialTurn.strip U hr ∘ f
  change Good x (fun t => ((z t).1.val,(z t).2.val)) ↔ Good x (fun t => ((z t).2.val,(z t).1.val))
  rw [goodPair,goodPair]
  exact and_comm

lemma across_norm (hr : r ≤ 1/2) (p : HandleData.Band U r) :
    ‖(across U hr p).1.val‖ = (1+p.2.val)/2 := by
  change ‖(1-(1-p.2.val)/2) • p.1.val.1.val‖ = _
  rw [norm_smul,p.1.val.1.property,mul_one,Real.norm_of_nonneg (by linarith [p.2.property.1] :
    0 ≤ 1-(1-p.2.val)/2)]
  ring

lemma across_right (hr : r ≤ 1/2) (p : U × Half r) (t : Both r) (ht : t.val = -p.2.val) :
    across U hr (p.1,t) = innerDisk (diskBand (by linarith : r < 1) p) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1-(1-t.val)/2) • p.1.val.1.val =
    (1/2:ℝ) • (1-p.2.val) • p.1.val.1.val
  rw [smul_smul,ht]
  congr 1
  ring

lemma whole_band (W : CornerManifold (d+1) X) (C : AttachmentCharts T)
    (ho : IsOpen U) (sub : U ⊆ {w | ‖w.2.val‖ < 1}) (pos : 0 < r) (hr : r ≤ 1/2)
    (sm : ∀ p, matchesAt (handlePlots q k) (tests A) G.whole (across U hr p))
    {w : Wall q k} (hw : w ∈ U) : WallBand C i G w := by
  have op := across_product ho hr
  have em : IsOpenEmbedding (G.whole ∘ across U hr) := by
    refine ⟨G.whole_emb.comp op.1.isEmbedding,?_⟩
    obtain ⟨V,o,e⟩ := G.whole_emb.isInducing.isOpen_iff.mp op.1.isOpen_range
    rw [range_comp,← e,image_preimage_eq_range_inter]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨p,rfl⟩,hp⟩
    have hh : p ∈ G.whole ⁻¹' V := hp
    rw [e] at hh
    obtain ⟨z,rfl⟩ := hh
    have a : ‖(across U hr z).1.val‖ < 1 := by
      rw [across_norm]; linarith [z.2.property.2]
    have b : ‖(across U hr z).2.val‖ < 1 := sub z.1.property
    exact inter_mem (mem_interior_iff_mem_nhds.mp (handle_interior W
      ((Nat.add_comm _ _).trans C.dim) G.whole_emb a b)) (o.mem_nhds hp)
  have lt : r < 1 := by linarith
  refine ⟨U,r,ho,hw,pos,sub,G.whole ∘ across U hr,
    Prod.map (fun x : U => C.H.insert i x.val) (height lt),diskBand lt,
    ⟨em,?_⟩,left_product C i ho sub lt,diskBandProduct lt ho,?_,fun p => ⟨p.1.val,rfl⟩,?_⟩
  · intro p n s f x hx
    exact (op.2 p n s f x hx).trans
      (sm p n s (across U hr ∘ f) x (congrArg (across U hr) hx))
  · intro p h
    constructor
    · exact Prod.ext rfl (Subtype.ext (show 1 - p.2.val = (1:ℝ) by rw [h,sub_zero]))
    exact Prod.ext (Subtype.ext (by simp [diskBand,polar,wall,h])) rfl
  intro p t ht
  have a : across U hr (p.1,t) = outerDisk (p.1.val,height lt p.2) :=
    congrArg Prod.swap (strip_eq hr p.1 t (height lt p.2) (congrArg (fun a : ℝ => 1-a) ht))
  refine ⟨(congrArg G.whole a).trans (G.whole_outer C _ _),?_⟩
  intro s hs
  exact (congrArg G.whole (across_right hr p s (by rw [ht,hs]))).trans (G.whole_inner C _)

/-- Smoothness of the stretched chart except on its reentrant edge. -/
def Regular (A : Atlas X (d+1)) (b : Handle q k → X) : Prop :=
  ∀ z, (‖z.1.val‖ ≠ 1/2 ∨ ‖z.2.val‖ < 1) → matchesAt (handlePlots q k) (tests A) b z

lemma band_of_regular (W : CornerManifold (d+1) X) (C : AttachmentCharts T)
    (h : Regular A G.whole) (w : Wall q k) (hw : ‖w.2.val‖ < 1) : WallBand C i G w := by
  let U := {w : Wall q k | ‖w.2.val‖ < 1}
  have o : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  exact G.whole_band W C o Subset.rfl (by norm_num : (0:ℝ) < 1/2) le_rfl
    (fun p => h _ (Or.inr p.1.property)) hw

lemma good_inner (p : Handle q k) :
    matchesAt (handlePlots q k) (handlePlots q k) innerDisk p := by
  intro n s f x _
  change Good x (fun y => ((f y).1.val,(f y).2.val)) ↔
    Good x (fun y => ((1/2:ℝ) • (f y).1.val,(f y).2.val))
  rw [goodPair,goodPair]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact Radial.ambient_comp (i := id) h isOpen_univ (mem_univ _)
      (g := fun z => (1/2:ℝ) • z) (by fun_prop)
  intro h
  have t := Radial.ambient_comp (i := id) h isOpen_univ (mem_univ _)
    (g := fun z => (2:ℝ) • z) (by fun_prop)
  obtain ⟨O,o,m,a,ha,e⟩ := t
  refine ⟨O,o,m,a,ha,e.trans (Eventually.of_forall fun y => ?_)⟩
  simp [smul_smul]

lemma good_outer (p : Wall q k × I) :
    matchesAt (pair (wallPlots q k) (ambient Subtype.val)) (handlePlots q k) outerDisk p := by
  intro n s f x _
  let y := fun a => (outerDisk (f a)).1.val
  have nz : y x ≠ 0 := norm_pos_iff.mp (by
    rw [show ‖y x‖ = 1-(f x).2.val/2 from outer_norm _]
    linarith [(f x).2.property.2])
  have norm (a) : ‖y a‖ = 1-(f a).2.val/2 := outer_norm _
  have unit (a) : Radial.normalizeV (y a) = (f a).1.1.val := by
    rw [Radial.normalizeV,norm]
    exact inv_smul_smul₀ (show (1-(f a).2.val/2:ℝ) ≠ 0 by linarith [(f a).2.property.2]) _
  change (Good x (fun a => ((f a).1.1.val,(f a).1.2.val)) ∧ Good x (fun a => (f a).2.val)) ↔
    Good x (fun a => (y a,(f a).1.2.val))
  rw [goodPair,goodPair]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have e : Good x (fun a => 1-(f a).2.val/2) :=
      Radial.ambient_comp (i := id) c isOpen_univ (mem_univ _) (g := fun t => 1-t/2) (by fun_prop)
    exact ⟨e.smul a,b⟩
  rintro ⟨a,b⟩
  refine ⟨⟨by simpa only [unit] using a.normalized nz,b⟩,?_⟩
  have e : Good x (fun a => 2*(1-‖y a‖)) :=
    Radial.ambient_comp (i := id) (a.norm nz) isOpen_univ (mem_univ _)
      (g := fun t => 2*(1-t)) (by fun_prop)
  have eq : (fun a => 2*(1-‖y a‖)) = fun a => (f a).2.val := by
    funext a
    rw [norm]
    ring
  rwa [eq] at e

lemma disk_of_regular (C : AttachmentCharts T) (h : Regular A G.whole)
    (p : Handle q k) (hp : p ∉ range wall) :
    matchesAt (handlePlots q k) (tests A) (G.map ∘ (RadialTurn.pieces C).disk i) p := by
  have lt : ‖p.1.val‖ < 1 := lt_of_le_of_ne p.1.property
    (fun e => hp ⟨(⟨_,e⟩,p.2),rfl⟩)
  have ne : ‖(innerDisk p).1.val‖ ≠ 1/2 := by
    change ‖(1/2:ℝ) • p.1.val‖ ≠ 1/2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  intro n s f x e
  exact (good_inner p n s f x e).trans
    (h _ (Or.inl ne) n s (innerDisk ∘ f) x (congrArg innerDisk e))

lemma inserted_of_regular (C : AttachmentCharts T) (h : Regular A G.whole)
    (w : Wall q k) (hw : ‖w.2.val‖ < 1) (t : I) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) (C.H.insert i w,t) := by
  let P := RadialTurn.pieces C
  let := C.H.compact
  have sub : range P.cyl ⊆ T.region := by
    rw [← RadialTurn.region C E]
    exact subset_union_left
  have em : IsEmbedding (G.map ∘ P.cyl) :=
    ((G.cont.comp_continuous P.cylinder.continuous
      (fun y => sub (mem_range_self y))).isClosedEmbedding (G.inj.comp P.cylinder.injective)).isEmbedding
  let j := Prod.map (C.H.insert i) (id : I → I)
  have ej : IsEmbedding j := (C.H.inserted i).prodMap .id
  have mj : ∀ u, matchesAt (pair (wallPlots q k) (ambient Subtype.val))
      (pair (charts C.H.M.smooth) (ambient Subtype.val)) j u := by
    intro u n s f x e
    exact and_congr (C.H.insertSmooth i u.1 n s (Prod.fst ∘ f) x (congrArg Prod.fst e)) Iff.rfl
  have op : range j ∈ 𝓝 (j (w,t)) := by
    let U := {w : Wall q k | ‖w.2.val‖ < 1}
    have o : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have b := (RadialTurn.insert_open C i o Subset.rfl).prodMap
      (IsOpenEmbedding.id (X := I))
    apply mem_of_superset (b.isOpen_range.mem_nhds (mem_range_self ((⟨w,hw⟩ : U),t)))
    rintro _ ⟨z,rfl⟩
    exact ⟨(z.1.val,z.2),rfl⟩
  apply throughPatch ej mj em _ _ (w,t) op
  · have eq : (G.map ∘ P.cyl) ∘ j = G.whole ∘ outerDisk :=
      funext fun z => (G.whole_outer C z.1 z.2).symm
    rw [eq]
    intro n s f x e
    exact (good_outer (w,t) n s f x e).trans
      (h (outerDisk (w,t)) (Or.inr hw) n s (outerDisk ∘ f) x (congrArg outerDisk e))
  · intro n s f g x e
    have a := e.fun_comp Prod.fst
    have b := (e.fun_comp Prod.snd).fun_comp Subtype.val
    refine and_congr ⟨fun h => CollarComparison.charts_congr h a,
      fun h => CollarComparison.charts_congr h a.symm⟩ ?_
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => b.congr_right
  · intro n s f x hf
    exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont hf.2))

lemma retained_or_inserted (C : AttachmentCharts T) (p : C.H.M.X × I)
    (h : (RadialTurn.pieces C).cyl p ∈ E.block i) :
    (∃ x : ↥T.keptSet, x.val ∈ E.footprint i ∧ p.1 = C.H.keep x) ∨
      ∃ w, ‖w.2.val‖ < 1 ∧ p.1 = C.H.insert i w := by
  rcases p with ⟨y,t⟩
  rcases Tubes.cover C y with ⟨x,rfl⟩|⟨j,w,rfl⟩
  · refine Or.inl ⟨x,?_,rfl⟩
    change RadialTurn.cyl C (C.H.keep x,t) ∈ _ at h
    rw [RadialTurn.keep] at h
    rcases h with ⟨z,hz,e⟩|⟨z,e⟩
    · cases T.cylinder.injective e
      exact hz
    obtain ⟨v,ev,_⟩ := (T.glue i _ _).mp e.symm
    exact Or.inl ⟨v,(congrArg Prod.fst ev).symm⟩
  have eq := Correction.unique E h
    (cyl_inside C (C.H.insert j w,t) j (Or.inl (mem_range_self _)))
  subst j
  rcases w.2.property.eq_or_lt with h|h
  · let z : Rim q k := (w.1,⟨_,h⟩)
    have hz : T.foot i (rim z.swap) ∈ T.keptSet := by
      intro bad
      obtain ⟨j,v,hv,e⟩ := mem_iUnion.mp bad
      have ji : j = i := by
        by_contra ne
        exact disjoint_left.mp (T.apart ne) ⟨v,e⟩ (mem_range_self _)
      subst j
      obtain rfl := (T.framed i).1.injective e
      exact (show ‖(rim z.swap).2.val‖ < 1 from hv).ne z.1.property
    exact Or.inl ⟨⟨_,hz⟩,Or.inl (mem_range_self _),
      ((C.H.meet _ _ _).mpr ⟨z.swap,rfl,rfl⟩).symm⟩
  exact Or.inr ⟨w,h,rfl⟩

open RimPlane

theorem compatible_of_regular (W : CornerManifold (d+1) X)
    (D : Coordinates C) (B : Upper C i D.radius)
    (ext : D.Extends B G) (reg : Regular A G.whole)
    (kept : ∀ x : ↥T.keptSet, x.val ∈ E.footprint i → ∀ t,
      (C.H.keep x,t) ∉ range (B.leftMap D.small) →
      matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
        (G.map ∘ (RadialTurn.pieces C).cyl) (C.H.keep x,t)) :
    Compatible D B G := by
  refine D.compatible_of_extension B G ext ?_ (G.disk_of_regular C reg)
    (G.band_of_regular W C reg)
  intro p hp hz
  rcases retained_or_inserted C p hp with ⟨x,hx,e⟩|⟨w,hw,e⟩
  · by_cases h : p ∈ range (B.leftMap D.small)
    · obtain ⟨z,rfl⟩ := h
      apply D.left_plot B G ext z
      intro a
      apply hz i (rim z.1)
      refine Prod.ext (B.center (leftSplit z).1 (congrArg Prod.snd a)) (Subtype.ext ?_)
      change 1 - z.2.val.1 = (1:ℝ)
      rw [a]
      norm_num
    rw [show p = (C.H.keep x,p.2) from Prod.ext e rfl] at h ⊢
    exact kept x hx _ h
  rw [show p = (C.H.insert i w,p.2) from Prod.ext e rfl]
  exact G.inserted_of_regular C reg w hw _

end Correction
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData SmoothManifolds.CornerData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Coordinates
variable (D : Coordinates C) (B : Upper C i D.radius)
open Correction

lemma half_bound : D.radius ≤ 1/2 := by linarith [D.depth]

/-- The collar of the reentrant edge inside the whole product disk.
Its domain includes both halves of the joining wall and the edge itself. -/
def bridge := across (range B.face) D.half_bound

def plane (p : HandleData.Band (range B.face) D.radius) : Rim q k × angle D.radius :=
  let z := B.faceProd.1.isEmbedding.toHomeomorph.symm p.1
  ((z.1,z.2.1),⟨(p.2.val,z.2.2.val),⟨abs_lt.mpr p.2.property,
    by rw [abs_of_nonneg z.2.2.property.1]; exact z.2.2.property.2⟩,Or.inr z.2.2.property.1⟩)

lemma face_inv (p : ↥(range B.face)) :
    B.face (B.faceProd.1.isEmbedding.toHomeomorph.symm p) = p.val :=
  congrArg Subtype.val (B.faceProd.1.isEmbedding.toHomeomorph.apply_symm_apply p)

lemma plane_plot (p) :
    matchesAt (bandPlots (range B.face) D.radius) (seamPlots q k _) (D.plane B) p := by
  intro n s f x _
  let u := fun y => B.faceProd.1.isEmbedding.toHomeomorph.symm (f y).1
  have eq := B.faceProd.2 (u x) n s u x rfl
  rw [show B.face ∘ u = (fun y => (f y).1.val) from funext fun _ => D.face_inv B _] at eq
  change Good x (fun y => ((u y).1.val,(u y).2.1.val,(u y).2.2.val)) ↔
    Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val)) at eq
  change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
    Good x (fun y => ((u y).1.val,(u y).2.1.val,((f y).2.val,(u y).2.2.val)))
  simp only [goodPair] at eq ⊢
  tauto

lemma plane_ne (p) (h : ‖(D.bridge B p).1.val‖ ≠ 1/2 ∨ ‖(D.bridge B p).2.val‖ < 1) :
    (D.plane B p).2.val ≠ 0 := by
  intro e
  rcases h with h|h
  · have ht : p.2.val = 0 := congrArg Prod.fst e
    exact h (by rw [bridge,across_norm,ht,add_zero])
  have a := (B.face_edge (B.faceProd.1.isEmbedding.toHomeomorph.symm p.1)).mpr
    (congrArg Prod.snd e)
  rw [D.face_inv B] at a
  exact h.ne a

lemma bridge_product : openProduct (bandPlots (range B.face) D.radius) (handlePlots q k)
    (D.bridge B) := across_product B.faceProd.1.isOpen_range D.half_bound

variable [T2Space X]

lemma bridge_raw (p) :
    RadialTurn.block T i (D.bridge B p) = raw (RadialTurn.pieces C) B D.small (D.plane B p) := by
  let z := D.plane B p
  let u := B.faceProd.1.isEmbedding.toHomeomorph.symm p.1
  rcases le_total 0 p.2.val with h|h
  · let l : Rim q k × leftHalf D.radius := (z.1,⟨z.2.val,z.2.property.1,h⟩)
    let t : Half D.radius := ⟨p.2.val,h,p.2.property.2⟩
    have e : B.leftMap D.small l = (C.H.insert i p.1.val,height D.small t) :=
      Prod.ext ((B.face_eq u).symm.trans (congrArg (C.H.insert i) (D.face_inv B p.1))) rfl
    have a : D.bridge B p = outerDisk (p.1.val,height D.small t) :=
      congrArg Prod.swap (RadialTurn.strip_eq D.half_bound p.1 p.2 (height D.small t) rfl)
    refine Eq.trans ?_ (raw_left (RadialTurn.pieces C) B D.small l).symm
    rw [a,e]
    exact (RadialTurn.insert C i _ _).symm
  let v : Rim q k × quadrant D.radius := (z.1,⟨z.2.val,z.2.property.1,h,u.2.2.property.1⟩)
  let t : Half D.radius := ⟨-p.2.val,neg_nonneg.mpr h,by linarith [p.2.property.1]⟩
  have e : B.rightMap D.small v = diskBand D.small (p.1,t) :=
    congrArg (Upper.spread D.small) (show Prod.map B.face id (Upper.rearrange v) = (p.1.val,t)
      from Prod.ext (D.face_inv B p.1) rfl)
  have a : D.bridge B p = innerDisk (diskBand D.small (p.1,t)) :=
    across_right D.half_bound (p.1,t) p.2 (neg_neg _).symm
  refine Eq.trans ?_ (raw_right (RadialTurn.pieces C) B D.small v).symm
  rw [a,e]
  rfl

open JointTopology.RelativeTrace
open private handleCont handleLocal from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

lemma regular_of_extension (G : Correction E i) (ext : D.Extends B G)
    (sm : ∀ z, z ∉ range (D.bridge B) → matchesAt (handlePlots q k) (tests A) G.whole z) :
    Regular A G.whole := by
  intro z hz
  by_cases a : z ∈ range (D.bridge B)
  · obtain ⟨p,rfl⟩ := a
    have op := D.bridge_product B
    apply throughPatch op.1.isEmbedding op.2 G.whole_emb handleLocal handleCont p
      (op.1.isOpen_range.mem_nhds (mem_range_self p))
    have e : G.whole ∘ D.bridge B = D.bent i ∘ D.plane B :=
      funext fun y => (congrArg G.map (D.bridge_raw B y)).trans (ext.raw_eq _)
    rw [e]
    intro n s f x hx
    exact (D.plane_plot B p n s f x hx).trans
      (D.bent_plot (i := i) _ (D.plane_ne B p hz) n s (D.plane B ∘ f) x (congrArg (D.plane B) hx))
  exact sm z a

end Coordinates
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData SmoothManifolds.CornerData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open JointTopology.RelativeTrace.Graph
open private interior_map from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

variable {H : T.Replacement} (R : T.RimChart H i)

lemma edge (p : angle R.radius) (h : p.val.1 ≤ 0) (k : p.val.2 ≤ 0) :
    (R.change p).val.2 = 0 := by
  refine le_antisymm (le_of_not_gt fun l => ?_) (R.half (R.change p).property)
  obtain ⟨O,o,e⟩ := R.openHalf
  have a : (R.change p).val ∈ O := by
    have m := (R.change p).property
    have n := (congrArg (fun D : Set Plane => (R.change p).val ∈ D) e).mp m
    exact n.1
  have b : (R.change p).val ∈ interior R.domain := by
    apply (congrArg (fun D : Set Plane => (R.change p).val ∈ interior D) e).mpr
    exact interior_maximal
      (inter_subset_inter (Subset.refl O) (show {z : Plane | 0 < z.2} ⊆ {z | 0 ≤ z.2}
        from fun z hz => le_of_lt (show 0 < z.2 from hz)))
      (o.inter (isOpen_lt continuous_const continuous_snd)) ⟨a,l⟩
  have hp := interior_map R.change.symm _ b
  rw [Homeomorph.symm_apply_apply] at hp
  let f := fun t : ℝ => (p.val.1+t,p.val.2+t)
  have hf : Continuous f := by unfold f; fun_prop
  have near : f ⁻¹' angle R.radius ∈ 𝓝 (0:ℝ) :=
    hf.continuousAt.preimage_mem_nhds (by simpa [f] using mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨t,ht,lt⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds near) (show Iio 0 ∈ 𝓝[<] (0:ℝ) from self_mem_nhdsWithin))
  have neg : t < 0 := lt
  rcases (show f t ∈ angle R.radius from ht).2 with a|a <;> simp only [f] at a <;> linarith

lemma in_zone (p : Rim k q × angle R.radius) :
    R.chart (p.1,R.change p.2) ∈ R.zone ↔ p.2.val ∈ square R.support := by
  constructor
  · rintro ⟨z,hz,ez⟩
    obtain rfl := R.emb.injective ez
    change (R.change.symm (R.change p.2)).val ∈ square R.support at hz
    rwa [Homeomorph.symm_apply_apply] at hz
  intro h
  exact ⟨_,show (R.change.symm (R.change p.2)).val ∈ square R.support by
    rw [Homeomorph.symm_apply_apply]; exact h,rfl⟩

lemma center_left (z : Rim k q) (p : leftHalf R.radius) (h : p.val = 0) :
    R.left (z,p) = (T.foot i (rim z),1) := by
  let u : quadrant R.radius := ⟨p.val,p.property.1,by rw [h]; exact le_rfl,by rw [h]; exact le_rfl⟩
  apply T.cylinder.injective
  rw [R.oldChart,(T.glue i _ _).mpr ⟨rim z,rfl,rfl⟩]
  exact (R.blockChart (z,u)).symm.trans (congrArg (T.disk i) (R.center (z,u) h))

variable (C) (i)

lemma left_smooth (p : Rim k q × leftHalf (C.rimChart i).radius)
    (hp : p.2.val ∉ square (C.rimChart i).support) (ht : ((C.rimChart i).left p).1 ∈ C.tube i) :
    matchesAt T.cylPlots (tests A) T.cyl ((C.rimChart i).left p) := by
  apply (smooth_off_rim C).1
  intro bad
  obtain ⟨j,hj⟩ := mem_iUnion.mp bad
  by_cases e : j = i
  · subst j
    rw [(C.rimChart i).oldChart] at hj
    exact hp ((in_zone (C.rimChart i) (p.1,il p.2)).mp hj)
  exact disjoint_left.mp (C.apart e) (subset_closure (C.localize j _ (subset_closure hj)))
    (subset_closure ht)

lemma left_exterior (p : Rim k q × leftHalf (C.rimChart i).radius)
    (a : p.2.val.1 = 0) (b : p.2.val.2 < 0) (ht : ((C.rimChart i).left p).1 ∈ C.tube i) :
    ((C.rimChart i).left p).1 ∉ ⋃ j, range (T.foot j) := by
  have upper : T.cyl ((C.rimChart i).left p) ∈ T.high := by
    rw [(C.rimChart i).oldChart]
    exact ((C.rimChart i).edge _).mpr (edge (C.rimChart i) (il p.2) a.le b.le)
  have kept : ((C.rimChart i).left p).1 ∈ T.keptSet := by
    obtain ⟨x,hx⟩ := show T.cyl ((C.rimChart i).left p) ∈ range C.H.upper by rwa [C.H.image]
    rcases Tubes.cover C x with ⟨y,rfl⟩|⟨j,w,rfl⟩
    · rw [C.H.oldEnd] at hx
      rw [← T.cylinder.injective hx]
      exact y.property
    rw [C.H.newEnd] at hx
    obtain ⟨v,hv,ev⟩ := (T.glue j _ _).mp hx.symm
    rw [hv]
    intro bad
    obtain ⟨l,u,hu,eu⟩ := mem_iUnion.mp bad
    have lj : l = j := by
      by_contra ne
      exact disjoint_left.mp (T.apart ne) ⟨u,eu⟩ (mem_range_self _)
    subst l
    obtain rfl := (T.framed j).1.injective eu
    have norm : ‖u.2.val‖ = 1 :=
      (congrArg (fun z : Handle k q => ‖z.2.val‖) ev).trans w.1.property
    exact (show ‖u.2.val‖ < 1 from hu).ne norm
  intro bad
  obtain ⟨j,w,hw⟩ := mem_iUnion.mp bad
  have ji : j = i := by
    by_contra ne
    exact disjoint_left.mp (C.apart ne) (subset_closure ((C.room j).2 ⟨w,hw⟩))
      (subset_closure ht)
  subst j
  have hn := w.2.property.eq_or_lt.resolve_right fun h => kept (mem_iUnion.mpr ⟨i,w,h,hw⟩)
  let z : Rim k q := (w.1,⟨w.2.val,hn⟩)
  let v : leftHalf (C.rimChart i).radius := ⟨0,by simp [square,(C.rimChart i).pos.trans (C.rimChart i).small],le_rfl⟩
  have e : (C.rimChart i).left p = (C.rimChart i).left (z,v) :=
    (Prod.ext hw.symm (((C.rimChart i).leftFace p).mpr a)).trans (center_left (C.rimChart i) z v rfl).symm
  exact b.ne (congrArg (fun y => y.2.val.2) ((C.rimChart i).leftProduct.1.injective e))


lemma slice_plot {D : Set Plane} {n} {s : Set (Euclidean n)} (f : s → D) (x : s)
    (z : Rim k q) :
    seamPlots k q D s (fun y => (z,f y)) x ↔ ambient Subtype.val s f x := by
  have a : Good x (fun _ => z.1.val) :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => z.1.val,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩
  have b : Good x (fun _ => z.2.val) :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => z.2.val,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩
  refine (goodSeam (x := x) _).trans ?_
  change Good x (fun _ => z.1.val) ∧ Good x (fun _ => z.2.val) ∧
    Good x (fun y => (f y).val.1) ∧ Good x (fun y => (f y).val.2) ↔
    Good x (fun y => ((f y).val.1,(f y).val.2))
  rw [goodPair, and_iff_right a, and_iff_right b]

lemma change_left (z : Rim k q) (p : leftHalf R.radius)
    (h : matchesAt T.cylPlots (tests A) T.cyl (R.left (z,p))) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ il) p := by
  intro n s f x hx
  subst p
  let u := fun y => (z,f y)
  let g := R.change ∘ il ∘ f
  let v := fun y => (z,g y)
  have e : T.cyl ∘ R.left ∘ u = R.chart ∘ v := funext fun y => R.oldChart (u y)
  refine (slice_plot f x z).symm.trans ((R.leftProduct.2 _ n s u x rfl).trans
    ((h n s (R.left ∘ u) x rfl).trans ?_))
  rw [e]
  exact (R.product _ n s v x rfl).symm.trans (slice_plot g x z)

lemma change_right (z : Rim k q) (p : quadrant R.radius)
    (h : matchesAt (handlePlots k q) (tests A) (T.disk i) (R.right (z,p))) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ ir) p := by
  intro n s f x hx
  subst p
  let u := fun y => (z,f y)
  let g := R.change ∘ ir ∘ f
  let v := fun y => (z,g y)
  have e : T.disk i ∘ R.right ∘ u = R.chart ∘ v := funext fun y => R.blockChart (u y)
  refine (slice_plot f x z).symm.trans ((R.rightProduct.2 _ n s u x rfl).trans
    ((h n s (R.right ∘ u) x rfl).trans ?_))
  rw [e]
  exact (R.product _ n s v x rfl).symm.trans (slice_plot g x z)

lemma right_regular (z : Rim k q) (p : quadrant (C.rimChart i).radius)
    (hp : p.val ∉ square (C.rimChart i).support) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ ir) p := by
  apply change_right i (C.rimChart i) z
  apply (smooth_off_rim C).2
  rw [(C.rimChart i).blockChart]
  exact fun h => hp ((in_zone _ (z,ir p)).mp h)

lemma left_regular (z : Rim k q) (p : leftHalf (C.rimChart i).radius)
    (hp : p.val ∉ square (C.rimChart i).support)
    (ht : ((C.rimChart i).left (z,p)).1 ∈ C.tube i) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ il) p :=
  change_left i (C.rimChart i) z _ (left_smooth C i (z,p) hp ht)

lemma kept_regular (z : Rim k q) (p : leftHalf (C.rimChart i).radius)
    (a : p.val.1 = 0) (b : p.val.2 < 0)
    (ht : ((C.rimChart i).left (z,p)).1 ∈ C.tube i) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ il) p :=
  change_left i (C.rimChart i) z _ (T.product _ (left_exterior C i (z,p) a b ht))

lemma norm_square (p : Plane) (a : ℝ) : p ∈ square a ↔ ‖p‖ < a := by
  rw [Prod.norm_def,max_lt_iff]
  exact Iff.rfl

lemma closed_support (p : Rim k q × leftHalf R.radius)
    (h : ‖p.2.val‖ ≤ R.support) : T.cyl (R.left p) ∈ closure R.zone := by
  let f : I → leftHalf R.radius := fun t => ⟨t.val • p.2.val,by
    refine ⟨(norm_square _ _).mpr ?_,mul_nonneg t.property.1 p.2.property.2⟩
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (h.trans_lt R.small)⟩
  let g := fun t => T.cyl (R.left (p.1,f t))
  have cf : Continuous f := (continuous_subtype_val.smul continuous_const).subtype_mk _
  have cg : Continuous g := T.cylinder.continuous.comp
    (R.leftProduct.1.continuous.comp (continuous_const.prodMk cf))
  have e : f 1 = p.2 := Subtype.ext (one_smul ℝ p.2.val)
  have a : (1:I) ∈ closure (Iio (1:I)) := by
    apply closure_mono (Ioo_subset_Iio_self (a := (0:I)))
    rw [closure_Ioo (show (0:I) ≠ 1 from zero_ne_one)]
    exact ⟨zero_le_one,le_rfl⟩
  have sub : g '' (Iio (1:I)) ⊆ R.zone := by
    rintro _ ⟨t,ht,rfl⟩
    unfold g
    rw [R.oldChart]
    apply (in_zone R (p.1,il (f t))).mpr
    apply (norm_square _ _).mpr
    change ‖t.val • p.2.val‖ < R.support
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_left h t.property.1).trans_lt
      (mul_lt_of_lt_one_left R.pos (show t.val < 1 from ht))
  have z := closure_mono sub (image_closure_subset_closure_image cg ⟨1,a,rfl⟩)
  change T.cyl (R.left (p.1,f 1)) ∈ _ at z
  rwa [e] at z

lemma left_room :
    ∃ b, (C.rimChart i).support < b ∧ b < (C.rimChart i).radius ∧
      ∀ p : Rim k q × leftHalf (C.rimChart i).radius, ‖p.2.val‖ ≤ b →
        ((C.rimChart i).left p).1 ∈ C.tube i := by
  let D := C.rimChart i
  obtain ⟨a,ha,ar⟩ := exists_between D.small
  let K : Set Plane := Metric.closedBall 0 a ∩ {z | 0 ≤ z.1}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_fst)
  have ka : K ⊆ range (Subtype.val : leftHalf D.radius → Plane) := by
    intro p hp
    have m : ‖p‖ ≤ a := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    exact ⟨⟨p,(norm_square _ _).mpr (m.trans_lt ar),hp.2⟩,rfl⟩
  let bad := {p : Rim k q × leftHalf D.radius | (D.left p).1 ∉ C.tube i}
  have cl : IsClosed bad := (C.room i).1.isClosed_compl.preimage
    D.leftProduct.1.continuous.fst
  have hc := ((isCompact_univ (X := Rim k q)).prod
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk ka)).inter_right cl
  let M := (univ ×ˢ (Subtype.val ⁻¹' K : Set (leftHalf D.radius))) ∩ bad
  have ok (p : Rim k q × leftHalf D.radius) (hp : ‖p.2.val‖ ≤ a) (hn : (D.left p).1 ∉ C.tube i) :
      p ∈ M := ⟨⟨mem_univ _,by
        refine ⟨?_,p.2.property.2⟩
        rwa [Metric.mem_closedBall,dist_zero_right]⟩,hn⟩
  by_cases h : M.Nonempty
  · obtain ⟨p,hp,l⟩ := hc.exists_isMinOn h (show ContinuousOn
      (fun z : Rim k q × leftHalf D.radius => ‖z.2.val‖) M by fun_prop)
    have lt : D.support < ‖p.2.val‖ := lt_of_not_ge fun he =>
      hp.2 (C.localize i _ (closed_support i D p he))
    obtain ⟨b,bh,bs⟩ := exists_between (lt_min ha lt)
    obtain ⟨ba,bp⟩ := lt_min_iff.mp bs
    exact ⟨b,bh,ba.trans ar,fun y hy => by
      by_contra hn
      exact bp.not_ge ((l (ok y (hy.trans ba.le) hn)).trans hy)⟩
  exact ⟨a,ha,ar,fun p hp => by
    by_contra hn
    exact h ⟨p,ok p hp hn⟩⟩

/-- Two-way smoothness on the outer band holds separately on the two
halves. On the retained ray the original product already supplies the tests. -/
theorem regular_band (z : Rim k q) :
    ∃ b, (C.rimChart i).support < b ∧ b < (C.rimChart i).radius ∧
      (∀ p : leftHalf (C.rimChart i).radius, ‖p.val‖ ≤ b →
        ((C.rimChart i).support ≤ ‖p.val‖ ∨ (p.val.1 = 0 ∧ p.val.2 < 0)) →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ il) p) ∧
      ∀ p : quadrant (C.rimChart i).radius, (C.rimChart i).support ≤ ‖p.val‖ →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ ir) p := by
  obtain ⟨b,bh,br,h⟩ := left_room C i
  refine ⟨b,bh,br,?_,fun p hp =>
    right_regular C i z p (fun e => hp.not_gt ((norm_square _ _).mp e))⟩
  rintro p hp (out|⟨a,l⟩)
  · exact left_regular C i z p (fun e => out.not_gt ((norm_square _ _).mp e)) (h (z,p) hp)
  exact kept_regular C i z p a l (h (z,p) hp)


variable [T2Space X]

/-- A common closed support in the normal plane. If a single angular slice
misses the original handle and its attaching cylinder, it detects regularity
of the plane change at that parameter for every angular slice. -/
def support : Set (angle (C.rimChart i).radius) :=
  {p | ‖p.val‖ ≤ (C.rimChart i).support ∧ ∀ z : Rim k q,
    (C.rimChart i).chart (z,(C.rimChart i).change p) ∈ range (RadialTurn.block T i)}

lemma compact_support : IsCompact (support C i) := by
  let D := C.rimChart i
  let K : Set Plane := Metric.closedBall 0 D.support ∩
    ({p | 0 ≤ p.1} ∪ {p | 0 ≤ p.2})
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have ka : K ⊆ range (Subtype.val : angle D.radius → Plane) := by
    intro p hp
    have m : ‖p‖ ≤ D.support := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    exact ⟨⟨p,(norm_square _ _).mpr (m.trans_lt D.small),hp.2⟩,rfl⟩
  have cl : IsClosed {p : angle D.radius | ∀ z : Rim k q,
      D.chart (z,D.change p) ∈ range (RadialTurn.block T i)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun z =>
      (isCompact_range (RadialTurn.block_emb T i).continuous).isClosed.preimage
        (D.emb.continuous.comp (continuous_const.prodMk D.change.continuous))
  have eq : {p : angle D.radius | ‖p.val‖ ≤ D.support} = Subtype.val ⁻¹' K := by
    ext p
    change _ ↔ p.val ∈ Metric.closedBall 0 D.support ∧ (0 ≤ p.val.1 ∨ 0 ≤ p.val.2)
    rw [and_iff_left p.property.2,Metric.mem_closedBall,dist_zero_right]
    rfl
  exact (show IsCompact {p : angle D.radius | ‖p.val‖ ≤ D.support} by
    rw [eq]; exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk ka).inter_right cl

lemma original_block_clear (E : T.Enlargement) :
    Disjoint (range (RadialTurn.block T i)) (Correction.rest E i) := by
  apply disjoint_left.mpr
  rintro _ h (⟨p,hp,rfl⟩|bad)
  · exact hp (Widen.foot_inside E i ((RadialTurn.cylinder_mem T i p).mp h))
  obtain ⟨j,x,hx⟩ := mem_iUnion.mp bad
  obtain ⟨u,rfl⟩ := h
  have h' : RadialTurn.block T i u ∈ range (RadialTurn.block T j.val) := by
    rw [RadialTurn.block_range]
    exact Or.inr ⟨x,hx⟩
  obtain ⟨v,hv⟩ := h'
  exact j.property (RadialTurn.unique T hv)

lemma regular_outside (z : Rim k q) :
    ∃ b, (C.rimChart i).support < b ∧ b < (C.rimChart i).radius ∧
      (∀ p : leftHalf (C.rimChart i).radius, ‖p.val‖ ≤ b → il p ∉ support C i →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ il) p) ∧
      ∀ p : quadrant (C.rimChart i).radius, ir p ∉ support C i →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart i).change ∘ ir) p := by
  obtain ⟨b,bh,br,hl,hr⟩ := regular_band C i z
  refine ⟨b,bh,br,?_,?_⟩
  · intro p hp hn
    rcases le_total (C.rimChart i).support ‖p.val‖ with a|a
    · exact hl p hp (Or.inl a)
    have f : ¬ ∀ y : Rim k q, (C.rimChart i).chart (y,(C.rimChart i).change (il p))
        ∈ range (RadialTurn.block T i) := fun h => hn ⟨a,h⟩
    obtain ⟨y,hy⟩ := not_forall.mp f
    apply change_left i _ y
    apply T.product
    intro h
    obtain ⟨j,w,e⟩ := mem_iUnion.mp h
    have ht := C.localize i _ (closed_support i _ (y,p) a)
    have eq : j = i := by
      by_contra ne
      exact disjoint_left.mp (C.apart ne) (subset_closure ((C.room j).2 ⟨w,e⟩))
        (subset_closure ht)
    subst j
    exact hy ((C.rimChart i).oldChart (y,p) ▸
      ((RadialTurn.cylinder_mem T i _).mpr ⟨w,e⟩))
  intro p hp
  apply hr
  by_contra! h
  apply hp
  refine ⟨h.le,fun y => ?_⟩
  rw [RadialTurn.block_range]
  exact Or.inr ⟨_,(C.rimChart i).blockChart (y,p)⟩

lemma supported_neighborhood (E : T.Enlargement) :
    ∃ V : Set (angle (C.rimChart i).radius), IsOpen V ∧ support C i ⊆ V ∧
      ∀ p ∈ closure V, ∀ z : Rim k q,
        (C.rimChart i).chart (z,(C.rimChart i).change p) ∈ E.block i ∧
        (C.rimChart i).chart (z,(C.rimChart i).change p) ∉ Correction.rest E i := by
  let D := C.rimChart i
  let f : Rim k q × angle D.radius → X := fun p => D.chart (p.1,D.change p.2)
  have cf : Continuous f := D.emb.continuous.comp
    (continuous_fst.prodMk (D.change.continuous.comp continuous_snd))
  obtain ⟨U,V,_,op,hu,hv,sub⟩ := generalized_tube_lemma (isCompact_univ (X := Rim k q))
    (compact_support C i) ((Correction.rest_closed E i).isOpen_compl.preimage cf) (by
      rintro ⟨z,p⟩ ⟨_,h⟩
      exact disjoint_left.mp (original_block_clear i E) (h.2 z))
  obtain ⟨W,o,h,c⟩ := (compact_support C i).exists_isOpen_closure_subset
    (op.mem_nhdsSet.mpr hv)
  refine ⟨W,o,h,?_⟩
  intro p hp z
  have clear : f (z,p) ∉ Correction.rest E i := sub ⟨hu (mem_univ _),c hp⟩
  refine ⟨(Correction.cover E i ?_).resolve_right clear,clear⟩
  rcases splitAngle (z,p) with ⟨u,e⟩|⟨u,e⟩
  · exact Or.inl ⟨_,(D.oldChart u).trans (congrArg f e)⟩
  exact Or.inr (mem_iUnion.mpr ⟨i,_,(D.blockChart u).trans (congrArg f e)⟩)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData SmoothManifolds.CornerData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
open JointTopology.RelativeTrace.Graph
open Surgery.Radial

lemma polar_injective {x y : V k} (hx : x ≠ 0)
    (a : normalizeV x = normalizeV y) (b : ‖x‖ = ‖y‖) : x = y := by
  unfold normalizeV at a
  rw [← b] at a
  exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hx)) a

lemma polar_interior (W : CornerManifold (d+1) X) (dim : k + q = d + 1)
    {D : Set Plane} {j : Rim k q × D → X} (hj : IsEmbedding j)
    (p : Rim k q × D) (hp : p.2.val ∈ interior D) : j p ∈ interior (range j) := by
  let e : V (d+1) ≃L[ℝ] V k × V q := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,dim])
  let s : V (d+1) → Plane := fun x =>
    (‖(e x).1‖-1+p.2.val.1,‖(e x).2‖-1+p.2.val.2)
  have cs : Continuous s := by unfold s; fun_prop
  let U := {x | (e x).1 ≠ 0 ∧ (e x).2 ≠ 0 ∧ s x ∈ interior D}
  have o : IsOpen U := (isOpen_ne_fun e.continuous.fst continuous_const).inter
    ((isOpen_ne_fun e.continuous.snd continuous_const).inter (isOpen_interior.preimage cs))
  let g : U → Rim k q × D := fun x =>
    ((⟨normalizeV (e x.val).1,normalizeV_norm x.property.1⟩,
      ⟨normalizeV (e x.val).2,normalizeV_norm x.property.2.1⟩),
      ⟨s x.val,interior_subset x.property.2.2⟩)
  have c := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ U))
  have cg : Continuous g :=
    ((((c.fst.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property.1).smul c.fst).subtype_mk _).prodMk
      (((c.snd.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property.2.1).smul c.snd).subtype_mk _)).prodMk
      ((cs.comp continuous_subtype_val).subtype_mk _)
  have ig : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    have he : s x.val = s y.val := congrArg (fun z => z.2.val) h
    unfold s at he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact Prod.ext (polar_injective x.property.1 (congrArg (fun z => z.1.1.val) h) (by linarith))
      (polar_injective x.property.2.1 (congrArg (fun z => z.1.2.val) h) (by linarith))
  apply interior_maximal (range_comp_subset_range g j) (corner_open W o (j ∘ g)
    (hj.continuous.comp cg) (hj.injective.comp ig))
  let y := e.symm (p.1.1.val,p.1.2.val)
  have ey : e y = (p.1.1.val,p.1.2.val) := e.apply_symm_apply _
  have es : s y = p.2.val := by simp [s,ey,p.1.1.property,p.1.2.property]
  have hy : y ∈ U := by
    change (e y).1 ≠ 0 ∧ (e y).2 ≠ 0 ∧ s y ∈ interior D
    rw [ey,es]
    exact ⟨norm_ne_zero_iff.mp (p.1.1.property.trans_ne one_ne_zero),
      norm_ne_zero_iff.mp (p.1.2.property.trans_ne one_ne_zero),hp⟩
  refine ⟨⟨y,hy⟩,congrArg j (Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext es))⟩
  · exact (congrArg normalizeV (congrArg Prod.fst ey)).trans (normalizeV_unit p.1.1.property)
  exact (congrArg normalizeV (congrArg Prod.snd ey)).trans (normalizeV_unit p.1.2.property)

lemma cut_frontier {Y B V : Set X} (h : JointCut A S Y B V) : Disjoint Y (interior V) := by
  obtain ⟨j,hj,z,side⟩ := h
  apply disjoint_left.mpr
  intro x hx hv
  let u : ↥Y := ⟨x,hx⟩
  let a : Both 1 := ⟨0,by constructor <;> norm_num⟩
  have c : Continuous (fun t => j (u,t)) := hj.1.continuous.comp (continuous_const.prodMk continuous_id)
  have near := c.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (show j (u,a) ∈ interior V by rw [z _ rfl]; exact hv))
  obtain ⟨b,hb,lt⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds near) (show Iio a ∈ 𝓝[<] a from self_mem_nhdsWithin))
  exact (show b.val < 0 from lt).not_ge ((side (u,b)).2.1.mp (interior_subset hb))

variable {H : T.Replacement} (R : T.RimChart H i)

lemma chart_region : range R.chart ⊆ T.region := by
  rintro _ ⟨⟨z,p⟩,rfl⟩
  obtain ⟨a,rfl⟩ := R.change.surjective p
  let f := fun y : Rim k q × angle R.radius => R.chart (y.1,R.change y.2)
  rcases splitAngle (z,a) with ⟨u,e⟩|⟨u,e⟩
  · exact Or.inl ⟨_,(R.oldChart u).trans (congrArg f e)⟩
  exact Or.inr (mem_iUnion.mpr ⟨i,_,(R.blockChart u).trans (congrArg f e)⟩)

lemma chart_away (W : CornerManifold (d+1) X) (dim : k + q = d+1)
    {B : Set X} (cut : JointCut A S T.low B T.region) :
    Disjoint (range R.chart) T.low := by
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ h
  have l : 0 < p.2.val.2 := lt_of_le_of_ne (R.half p.2.property)
    (fun he => disjoint_left.mp T.ends_disjoint h ((R.edge p).mpr he.symm))
  obtain ⟨O,o,e⟩ := R.openHalf
  have a := (congrArg (fun D : Set Plane => p.2.val ∈ D) e).mp p.2.property
  have b : p.2.val ∈ interior R.domain := by
    apply (congrArg (fun D : Set Plane => p.2.val ∈ interior D) e).mpr
    exact interior_maximal
      (inter_subset_inter (Subset.refl O) (show {z : Plane | 0 < z.2} ⊆ {z | 0 ≤ z.2}
        from fun z hz => le_of_lt (show 0 < z.2 from hz)))
      (o.inter (isOpen_lt continuous_const continuous_snd)) ⟨a.1,l⟩
  exact disjoint_left.mp (cut_frontier cut) h
    (interior_mono (chart_region R) (polar_interior W dim R.emb p b))

def chart : Rim k q × angle R.radius → ↥T.region := fun p =>
  ⟨R.chart (p.1,R.change p.2),chart_region R (mem_range_self _)⟩

lemma chart_open : IsOpenEmbedding (chart R) := by
  let b := (Homeomorph.refl (Rim k q)).prodCongr R.change
  have e : IsEmbedding (chart R) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (R.emb.comp b.isEmbedding)
  refine ⟨e,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨z,rfl⟩
  have a : range R.chart ∈ 𝓝[T.region] (chart R z).val := R.neighborhood (b z)
  rw [← map_nhds_subtype_val,mem_map] at a
  apply mem_of_superset a
  rintro y ⟨u,hu⟩
  obtain ⟨p,rfl⟩ := b.surjective u
  exact ⟨p,Subtype.ext hu⟩

lemma of_region (E : T.Enlargement) (i : Fin m) (e : ↥T.region ≃ₜ ↥T.region)
    (off : ∀ x, x.val ∉ E.block i → e x = x)
    (fix : ∀ x, x.val ∈ T.low ∪ T.high ∪ E.exterior → e x = x) :
    ∃ G : Correction E i, ∀ x, G.map x.val = (e x).val := by
  let f : X → X := fun x => if h : x ∈ T.region then (e ⟨x,h⟩).val else x
  have core (x : ↥T.region) : f x.val = (e x).val := by simp [f,x.property]
  have out (x) (h : x ∉ T.region) : f x = x := by simp [f,h]
  have far (x) (h : x ∉ E.block i) : f x = x := by
    by_cases b : x ∈ T.region
    · exact (core ⟨x,b⟩).trans (congrArg Subtype.val (off ⟨x,b⟩ h))
    exact out x b
  have inj : Function.Injective f := by
    intro x y eq
    by_cases a : x ∈ T.region <;> by_cases b : y ∈ T.region
    · have h := (core ⟨x,a⟩).symm.trans (eq.trans (core ⟨y,b⟩))
      exact congrArg (fun u : ↥T.region => u.val) (e.injective (Subtype.ext h))
    · have h : (e ⟨x,a⟩).val = y := (core ⟨x,a⟩).symm.trans (eq.trans (out y b))
      exact (b (h ▸ (e ⟨x,a⟩).property)).elim
    · have h : (e ⟨y,b⟩).val = x := (core ⟨y,b⟩).symm.trans (eq.symm.trans (out x a))
      exact (a (h ▸ (e ⟨y,b⟩).property)).elim
    rwa [out x a,out y b] at eq
  refine ⟨⟨f,?_,inj,?_,far,?_⟩,core⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (core x).symm
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_contra bad
      exact bad (show f x ∈ E.block i by rw [inj (far (f x) bad)]; exact hx)
    intro hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,Block.block_in E i hy⟩
    have h : f x.val = y := (core x).trans (congrArg Subtype.val hx)
    refine ⟨x.val,?_,h⟩
    by_contra bad
    exact bad ((h.symm.trans (far x.val bad)) ▸ hy)
  · intro x hx
    by_cases b : x ∈ T.region
    · exact (core ⟨x,b⟩).trans (congrArg Subtype.val (fix ⟨x,b⟩ hx))
    exact out x b

variable [T2Space X]

/-- Replace just the plane coordinate of the original rounding. Both levels
are fixed pointwise, as are all exterior lines of the chosen enlargement. -/
theorem change_inside (W : CornerManifold (d+1) X) (dim : k+q = d+1)
    {B : Set X} (cut : JointCut A S T.low B T.region) (E : T.Enlargement)
    (K : Set (angle R.radius)) (hk : IsCompact K)
    (inside : ∀ p ∈ K, ∀ z : Rim k q,
      R.chart (z,R.change p) ∈ E.block i ∧ R.chart (z,R.change p) ∉ Correction.rest E i)
    (J : angle R.radius ≃ₜ R.domain)
    (outside : ∀ p ∉ K, J p = R.change p)
    (boundary : ∀ p, (R.change p).val.2 = 0 → J p = R.change p) :
    ∃ G : Correction E i,
      (∀ z p, G.map (R.chart (z,R.change p)) = R.chart (z,J p)) ∧
      ∀ x ∉ Subtype.val '' (chart R '' (univ ×ˢ K)), G.map x = x := by
  let L := chart R '' (univ ×ˢ K)
  have hl : IsCompact L := ((isCompact_univ (X := Rim k q)).prod hk).image (chart_open R).continuous
  let g := (Homeomorph.refl (Rim k q)).prodCongr (J.trans R.change.symm)
  have ge (p : Rim k q × angle R.radius) (h : J p.2 = R.change p.2) : g p = p :=
    Prod.ext rfl (by change R.change.symm (J p.2) = p.2; rw [h,Homeomorph.symm_apply_apply])
  obtain ⟨e,he,eo⟩ := extendChart (chart_open R) g L
    (hl.isClosed.closure_eq.symm ▸ (show L ⊆ range (chart R) from image_subset_range _ _))
    (fun p h => ge p (outside p.2 (fun hp => h ⟨p,⟨mem_univ _,hp⟩,rfl⟩)))
  have off (x : ↥T.region) (h : x.val ∉ E.block i) : e x = x := by
    apply eo
    rintro ⟨p,hp,rfl⟩
    exact h (inside _ hp.2 _).1
  have fix (x : ↥T.region) (h : x.val ∈ T.low ∪ T.high ∪ E.exterior) : e x = x := by
    by_cases hx : x ∈ L
    · obtain ⟨p,hp,rfl⟩ := hx
      rcases h with (lo|hi)|out
      · exact (disjoint_left.mp (chart_away R W dim cut) (mem_range_self _) lo).elim
      · rw [he,ge p (boundary p.2 ((R.edge _).mp hi))]
      obtain ⟨v,hv,ev⟩ := out
      exact ((inside _ hp.2 _).2 (Or.inl ⟨v,fun a => hv (mem_iUnion.mpr ⟨i,a⟩),ev⟩)).elim
    exact eo x hx
  obtain ⟨G,hG⟩ := of_region E i e off fix
  refine ⟨G,?_,?_⟩
  · intro z p
    refine (hG (chart R (z,p))).trans ((congrArg Subtype.val (he _)).trans ?_)
    change R.chart (z,R.change (R.change.symm (J p))) = _
    rw [Homeomorph.apply_symm_apply]
  intro x hx
  by_cases b : x ∈ T.region
  · exact (hG ⟨x,b⟩).trans (congrArg Subtype.val (eo _ (fun a => hx ⟨_,a,rfl⟩)))
  exact G.fixed _ (fun h => b (Block.block_in E i h))


variable (C) (i) (E)

/-- A compact patch with room around every parameter where regularity
has not already been proved. -/
structure Patch where
  K : Set (angle (C.rimChart i).radius)
  compact : IsCompact K
  room : support C i ⊆ interior K
  inside : ∀ p ∈ K, ∀ z : Rim k q,
    (C.rimChart i).chart (z,(C.rimChart i).change p) ∈ E.block i ∧
    (C.rimChart i).chart (z,(C.rimChart i).change p) ∉ Correction.rest E i

lemma patches_in (δ : ℝ) (hδ : (C.rimChart i).support < δ) :
    ∃ L : Patch C E i, L.K ⊆ {p | ‖p.val‖ < δ} := by
  obtain ⟨O,o,h,ok⟩ := supported_neighborhood C i E
  have a : IsOpen (square (C.rimChart i).radius) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have b : IsClosed ({p : Plane | 0 ≤ p.1} ∪ {p : Plane | 0 ≤ p.2}) :=
    (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd)
  have lc : IsLocallyClosed (angle (C.rimChart i).radius) :=
    a.isLocallyClosed.inter b.isLocallyClosed
  let := lc.locallyCompactSpace
  have u : IsOpen {p : angle (C.rimChart i).radius | ‖p.val‖ < δ} :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  obtain ⟨K,c,r,s⟩ := exists_compact_between (compact_support C i) (o.inter u)
    (fun p hp => ⟨h hp,hp.1.trans_lt hδ⟩)
  exact ⟨⟨K,c,r,fun p hp => ok p (subset_closure (s hp).1)⟩,fun _ hp => (s hp).2⟩

lemma patches : Nonempty (Patch C E i) := by
  obtain ⟨L,_⟩ := patches_in C E i _ (C.rimChart i).small
  exact ⟨L⟩

variable {C i E}

namespace Patch
variable (L : Patch C E i)

def zone : Set X := Subtype.val '' (chart (C.rimChart i) '' (univ ×ˢ L.K))

lemma closed : IsClosed L.zone :=
  (((isCompact_univ.prod L.compact).image (chart_open (C.rimChart i)).continuous).image
    continuous_subtype_val).isClosed

lemma in_block : L.zone ⊆ E.block i := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact (L.inside _ hp.2 p.1).1

lemma away_low (W : CornerManifold (d+1) X) {B : Set X}
    (cut : JointCut A S T.low B T.region) : Disjoint L.zone T.low := by
  apply (chart_away (C.rimChart i) W C.dim cut).mono_left
  rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
  exact mem_range_self _

lemma away_rest : Disjoint L.zone (Correction.rest E i) := by
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact (L.inside _ hp.2 p.1).2

omit [T2Space X] in
lemma disk_coordinates (p : Handle k q) (z : Rim k q) (v : angle (C.rimChart i).radius)
    (e : (C.rimChart i).chart (z,(C.rimChart i).change v) = T.disk i p) :
    ∃ t : quadrant (C.rimChart i).radius, ir t = v ∧ (C.rimChart i).right (z,t) = p := by
  have a : v.val.1 ≤ 0 ∧ 0 ≤ v.val.2 := by
    rcases le_or_gt 0 v.val.1 with b|b
    · let l : leftHalf (C.rimChart i).radius := ⟨v.val,v.property.1,b⟩
      obtain ⟨w,hw,_⟩ := (T.glue i _ _).mp (((C.rimChart i).oldChart (z,l)).trans e)
      have zero : v.val.1 = 0 :=
        ((C.rimChart i).leftFace (z,l)).mp (congrArg Prod.snd hw)
      refine ⟨zero.le,le_of_not_gt fun neg => ?_⟩
      have ht : ((C.rimChart i).left (z,l)).1 ∈ C.tube i :=
        (C.room i).2 ⟨w,(congrArg Prod.fst hw).symm⟩
      exact left_exterior C i (z,l) zero neg ht
        (mem_iUnion.mpr ⟨i,w,(congrArg Prod.fst hw).symm⟩)
    exact ⟨b.le,v.property.2.resolve_left (not_le.mpr b)⟩
  let t : quadrant (C.rimChart i).radius := ⟨v.val,v.property.1,a⟩
  exact ⟨t,rfl,(T.disks i).injective (((C.rimChart i).blockChart (z,t)).trans e)⟩

omit [T2Space X] in
lemma cylinder_coordinates (p : T.N.X × I) (z : Rim k q) (v : angle (C.rimChart i).radius)
    (e : (C.rimChart i).chart (z,(C.rimChart i).change v) = T.cyl p) :
    ∃ l : leftHalf (C.rimChart i).radius, il l = v ∧ (C.rimChart i).left (z,l) = p := by
  have a : 0 ≤ v.val.1 := by
    by_contra! neg
    let t : quadrant (C.rimChart i).radius :=
      ⟨v.val,v.property.1,neg.le,v.property.2.resolve_left (not_le.mpr neg)⟩
    obtain ⟨w,_,hw⟩ := (T.glue i _ _).mp (((C.rimChart i).blockChart (z,t)).trans e).symm
    exact neg.ne (((C.rimChart i).rightWall (z,t)).mp ⟨w,hw⟩)
  let l : leftHalf (C.rimChart i).radius := ⟨v.val,v.property.1,a⟩
  exact ⟨l,rfl,T.cylinder.injective (((C.rimChart i).oldChart (z,l)).trans e)⟩

lemma disk_in (p : Handle k q) (u : T.disk i p ∈ (C.rimChart i).zone) :
    T.disk i p ∈ L.zone := by
  obtain ⟨⟨z,u⟩,hu,eu⟩ := u
  let v := (C.rimChart i).change.symm u
  have a : ‖v.val‖ < (C.rimChart i).support := (norm_square _ _).mp hu
  have e : (C.rimChart i).chart (z,(C.rimChart i).change v) = T.disk i p := by
    unfold v
    rw [Homeomorph.apply_symm_apply]
    exact eu
  obtain ⟨t,et,_⟩ := disk_coordinates p z v e
  have hv : v ∈ support C i := by
    refine ⟨a.le,fun y => ?_⟩
    rw [RadialTurn.block_range,← et]
    exact Or.inr ⟨_,(C.rimChart i).blockChart (y,t)⟩
  exact ⟨_,⟨(z,v),⟨mem_univ _,interior_subset (L.room hv)⟩,rfl⟩,e⟩

lemma outside_disk (p : Handle k q) (h : T.disk i p ∉ L.zone) :
    matchesAt (handlePlots k q) (tests A) (T.disk i) p :=
  (smooth_off_rim C).2 i p (fun a => h (L.disk_in p a))

lemma outside_glue (w : Wall k q) (h : T.cyl (T.foot i w,1) ∉ L.zone) :
    T.signedWall i w := by
  apply C.glue
  rw [(T.glue i _ _).mpr ⟨w,rfl,rfl⟩] at h ⊢
  exact fun a => h (L.disk_in _ a)

end Patch

omit [T2Space X] in
lemma chart_plot {D : Set Plane} (j : D → R.domain) (p : Rim k q × D)
    (h : matchesAt (ambient Subtype.val) (ambient Subtype.val) j p.2) :
    matchesAt (seamPlots k q D) (tests A) (R.chart ∘ Prod.map id j) p := by
  intro n s f x e
  let g := Prod.map id j ∘ f
  refine Iff.trans ?_ (R.product _ n s g x rfl)
  refine (goodSeam (x := x) f).trans (Iff.trans ?_ (goodSeam (x := x) g).symm)
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← goodPair,← goodPair]
  exact h n s (Prod.snd ∘ f) x (congrArg Prod.snd e)

omit [T2Space X] in
lemma on_left {b : T.N.X × I → X} (hb : IsEmbedding b)
    (j : leftHalf R.radius → R.domain)
    (eq : ∀ p, b (R.left p) = R.chart (p.1,j p.2))
    (p : Rim k q × leftHalf R.radius)
    (h : matchesAt (ambient Subtype.val) (ambient Subtype.val) j p.2) :
    matchesAt T.cylPlots (tests A) b (R.left p) := by
  have op := R.leftProduct
  apply throughPatch op.1.isEmbedding op.2 hb _ _ p (op.1.isOpen_range.mem_nhds (mem_range_self _))
  · rw [show b ∘ R.left = R.chart ∘ Prod.map id j from funext eq]
    exact chart_plot R j p h
  · intro n s f g x e
    have a := e.fun_comp Prod.fst
    have t := (e.fun_comp Prod.snd).fun_comp Subtype.val
    refine and_congr ⟨fun h => CollarComparison.charts_congr h a,
      fun h => CollarComparison.charts_congr h a.symm⟩ ?_
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => t.congr_right
  · intro n s f x hf
    exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont hf.2))

open JointTopology.RelativeTrace
open private handleCont handleLocal from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

omit [T2Space X] in
lemma on_right {b : Handle k q → X} (hb : IsEmbedding b)
    (j : quadrant R.radius → R.domain)
    (eq : ∀ p, b (R.right p) = R.chart (p.1,j p.2))
    (p : Rim k q × quadrant R.radius)
    (h : matchesAt (ambient Subtype.val) (ambient Subtype.val) j p.2) :
    matchesAt (handlePlots k q) (tests A) b (R.right p) := by
  have op := R.rightProduct
  apply throughPatch op.1.isEmbedding op.2 hb handleLocal handleCont p
    (op.1.isOpen_range.mem_nhds (mem_range_self _))
  rw [show b ∘ R.right = R.chart ∘ Prod.map id j from funext eq]
  exact chart_plot R j p h

namespace Patch
variable (L : Patch C E i)

lemma outside_cylinder (sub : E.footprint i ⊆ C.tube i) (p : T.N.X × I)
    (hp : p.1 ∈ E.footprint i) (h : T.cyl p ∉ L.zone) :
    matchesAt T.cylPlots (tests A) T.cyl p := by
  by_cases a : T.cyl p ∈ (C.rimChart i).zone
  · obtain ⟨⟨z,u⟩,hu,eu⟩ := a
    let D := C.rimChart i
    let v := D.change.symm u
    have sm : ‖v.val‖ < D.support := (norm_square _ _).mp hu
    have e : D.chart (z,D.change v) = T.cyl p := by
      unfold v
      rw [Homeomorph.apply_symm_apply]
      exact eu
    have out : v ∉ support C i := fun hv =>
      h ⟨_,⟨(z,v),⟨mem_univ _,interior_subset (L.room hv)⟩,rfl⟩,e⟩
    have le : 0 ≤ v.val.1 := by
      by_contra! neg
      let t : quadrant D.radius :=
        ⟨v.val,v.property.1,neg.le,v.property.2.resolve_left (not_le.mpr neg)⟩
      apply out
      refine ⟨sm.le,fun y => ?_⟩
      rw [RadialTurn.block_range]
      exact Or.inr ⟨_,D.blockChart (y,t)⟩
    let l : leftHalf D.radius := ⟨v.val,v.property.1,le⟩
    have ep : D.left (z,l) = p := T.cylinder.injective ((D.oldChart (z,l)).trans e)
    obtain ⟨b,bh,_,hl,_⟩ := regular_outside C i z
    rw [← ep]
    exact on_left D T.cylinder (D.change ∘ il) D.oldChart (z,l)
      (hl l (sm.trans bh).le out)
  apply (smooth_off_rim C).1
  intro bad
  obtain ⟨j,hj⟩ := mem_iUnion.mp bad
  have ne : j ≠ i := fun e => a (e ▸ hj)
  exact disjoint_left.mp (C.apart ne) (subset_closure (C.localize j _ (subset_closure hj)))
    (subset_closure (sub hp))


/-- Away from the vertex, the two summands require two separate plot tests.
Across the common wall the raw transverse derivatives need not agree. -/
structure ReplacementPlane where
  map : angle (C.rimChart i).radius ≃ₜ (C.rimChart i).domain
  outside : ∀ p ∉ L.K, map p = (C.rimChart i).change p
  edge : ∀ p, ((C.rimChart i).change p).val.2 = 0 → map p = (C.rimChart i).change p
  left : ∀ p : leftHalf (C.rimChart i).radius, il p ∈ L.K → p.val ≠ 0 →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (map ∘ il) p
  right : ∀ p : quadrant (C.rimChart i).radius, ir p ∈ L.K → p.val ≠ 0 →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (map ∘ ir) p

lemma transfer (W : CornerManifold (d+1) X) {B : Set X}
    (cut : JointCut A S T.low B T.region) (sub : E.footprint i ⊆ C.tube i)
    (J : L.ReplacementPlane) :
    ∃ G : Correction E i, (∀ z p, G.map ((C.rimChart i).chart (z,(C.rimChart i).change p)) =
        (C.rimChart i).chart (z,J.map p)) ∧ (∀ x ∉ L.zone, G.map x = x) ∧
      (∀ p : T.N.X × I, p.1 ∈ E.footprint i → (∀ z, p ≠ (T.foot i (rim z),1)) →
        matchesAt T.cylPlots (tests A) (G.map ∘ T.cyl) p) ∧
      (∀ p, (∀ z, p ≠ wall (rim z)) →
        matchesAt (handlePlots k q) (tests A) (G.map ∘ T.disk i) p) := by
  obtain ⟨G,onChart,off⟩ := change_inside (C.rimChart i) W C.dim cut E L.K L.compact
    L.inside J.map J.outside J.edge
  have loc {Y : Type} [TopologicalSpace Y] {f : Y → X} (cf : Continuous f)
      {y : Y} (h : f y ∉ L.zone) : G.map ∘ f =ᶠ[𝓝 y] f := by
    filter_upwards [cf.continuousAt.preimage_mem_nhds
      (L.closed.isOpen_compl.mem_nhds h)] with z hz
    exact off _ hz
  have emb {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {f : Y → X} (ef : IsEmbedding f)
      (h : range f ⊆ T.region) : IsEmbedding (G.map ∘ f) :=
    ((G.cont.comp_continuous ef.continuous
      (fun z => h (mem_range_self z))).isClosedEmbedding (G.inj.comp ef.injective)).isEmbedding
  let D := C.rimChart i
  refine ⟨G,onChart,off,?_,?_⟩
  · let := T.compact
    have em := emb T.cylinder subset_union_left
    intro p hp ne
    by_cases h : T.cyl p ∈ L.zone
    · obtain ⟨_,⟨⟨z,v⟩,hv,rfl⟩,e⟩ := h
      obtain ⟨l,rfl,el⟩ := cylinder_coordinates p z v e
      have a : l.val ≠ 0 := fun eq => ne z (el.symm.trans (center_left D z l eq))
      rw [← el]
      apply on_left D em (J.map ∘ il) _ (z,l) (J.left l hv.2 a)
      intro u
      exact (congrArg G.map (D.oldChart u)).trans (onChart _ _)
    exact Correction.matches_germ em T.cylinder (loc T.cylinder.continuous h)
      (L.outside_cylinder sub p hp h)
  · have em := emb (T.disks i) (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    intro p ne
    by_cases h : T.disk i p ∈ L.zone
    · obtain ⟨_,⟨⟨z,v⟩,hv,rfl⟩,e⟩ := h
      obtain ⟨t,rfl,et⟩ := disk_coordinates p z v e
      have a : t.val ≠ 0 := fun eq => ne z (et.symm.trans (D.center (z,t) eq))
      rw [← et]
      apply on_right D em (J.map ∘ ir) _ (z,t) (J.right t hv.2 a)
      intro u
      exact (congrArg G.map (D.blockChart u)).trans (onChart _ _)
    exact Correction.matches_germ em (T.disks i) (loc (T.disks i).continuous h)
      (L.outside_disk p h)

end Patch
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery Surgery.TraceCharts
open SmoothManifolds.ModelData SmoothManifolds.CornerData
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {H : T.Replacement} (R : T.RimChart H i)
variable {n : ℕ} {s : Set (Euclidean n)}

include H in
lemma free_test (p : s → Handle k q) (x : s) (h : ∀ y, p y ∈ freeFace k q) :
    handlePlots k q s p x ↔ tests A s (T.disk i ∘ p) x := by
  let w : s → Wall q k := fun y => (⟨(p y).2.val,h y⟩,(p y).1)
  rw [show T.disk i ∘ p = H.upper ∘ H.insert i ∘ w from funext fun y => (H.newEnd i (w y)).symm]
  refine Iff.trans ?_ ((H.insertSmooth i _ n s w x rfl).trans
    (H.smooth _ n s (H.insert i ∘ w) x rfl))
  constructor <;> intro hp <;>
    exact Radial.ambient_comp hp isOpen_univ (mem_univ _)
      (contDiff_snd.prodMk contDiff_fst).contDiffOn

include H in
lemma kept_test (p : s → T.N.X × I) (x : s) (a : ∀ y, (p y).2 = 1)
    (b : ∀ y, T.cyl (p y) ∈ T.high) :
    T.cylPlots s p x ↔ tests A s (T.cyl ∘ p) x := by
  have m (y : s) : (p y).1 ∈ T.keptSet := by
    rcases b y with ⟨u,hu,e⟩ | h
    · rw [← T.cylinder.injective e]
      exact hu.2
    obtain ⟨j,v,hv,e⟩ := mem_iUnion.mp h
    obtain ⟨w,hw,ew⟩ := (T.glue j _ _).mp e.symm
    rw [hw]
    intro bad
    obtain ⟨l,u,hu,eu⟩ := mem_iUnion.mp bad
    have lj : l = j := by
      by_contra ne
      exact disjoint_left.mp (T.apart ne) ⟨u,eu⟩ (mem_range_self _)
    subst l
    obtain rfl := (T.framed j).1.injective eu
    rw [← ew] at hv
    exact (show ‖u.2.val‖ < 1 from hu).ne hv
  let w : s → ↥T.keptSet := fun y => ⟨_,m y⟩
  have e : T.cyl ∘ p = H.upper ∘ H.keep ∘ w := by
    funext y
    exact (congrArg T.cyl (show p y = ((w y).val,1) from Prod.ext rfl (a y))).trans (H.oldEnd (w y)).symm
  rw [e]
  refine Iff.trans ?_ ((H.keepSmooth _ n s w x rfl).trans (H.smooth _ n s (H.keep ∘ w) x rfl))
  exact and_iff_left (show ambient Subtype.val s (Prod.snd ∘ p) x from
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,
      Eventually.of_forall fun y => (congrArg Subtype.val (a y)).symm⟩)

def ray (t : ℝ) (h : |t| < R.radius) : angle R.radius :=
  ⟨(min t 0,min (-t) 0),by
    rcases le_total t 0 with a|a
    · simp [square,min_eq_left a,min_eq_right (neg_nonneg.mpr a),h,
        (abs_nonneg t).trans_lt h]
    · simp [square,min_eq_right a,min_eq_left (neg_nonpos.mpr a),h,
        (abs_nonneg t).trans_lt h],by
    rcases le_total t 0 with a|a
    · exact Or.inr (le_min (neg_nonneg.mpr a) le_rfl)
    · exact Or.inl (le_min a le_rfl)⟩

def coord (t : ℝ) : ℝ :=
  if h : |t| < R.radius then (R.change (ray R t h)).val.1 else t

lemma ray_eq (t : ℝ) (h : |t| < R.radius) :
    (R.change (ray R t h)).val = (coord R t,0) := by
  unfold coord
  rw [dite_eq_left h]
  exact Prod.ext rfl (edge R _ (min_le_right _ _) (min_le_right _ _))

lemma coord_inj : InjOn (coord R) (Ioo (-R.radius) R.radius) := by
  intro x hx y hy e
  have inj : ray R x (abs_lt.mpr hx) = ray R y (abs_lt.mpr hy) := by
    apply R.change.injective
    apply Subtype.ext
    rw [ray_eq,ray_eq,e]
  have d (t : ℝ) (h : |t| < R.radius) :
      (ray R t h).val.1 - (ray R t h).val.2 = t := by
    change min t 0 - min (-t) 0 = t
    rcases le_total t 0 with a|a
    · rw [min_eq_left a,min_eq_right (neg_nonneg.mpr a),sub_zero]
    rw [min_eq_right a,min_eq_left (neg_nonpos.mpr a),zero_sub,neg_neg]
  exact (d x _).symm.trans ((congrArg (fun u => u.val.1-u.val.2) inj).trans (d y _))

lemma coord_cont : ContinuousOn (coord R) (Ioo (-R.radius) R.radius) := by
  let J := Ioo (-R.radius) R.radius
  let f : J → angle R.radius := fun t => ray R t.val (abs_lt.mpr t.property)
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun t : J => (min t.val 0,min (-t.val) 0))
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict]
  have e : J.domRestrict (coord R) = fun t => (R.change (f t)).val.1 :=
    funext fun t => (dite_eq_left (abs_lt.mpr t.property))
  rw [e]
  exact (continuous_subtype_val.comp (R.change.continuous.comp cf)).fst

lemma coord_zero (z : Rim k q) : coord R 0 = 0 := by
  have h : |(0:ℝ)| < R.radius := by rw [abs_zero]; exact R.pos.trans R.small
  let u : quadrant R.radius := ⟨(ray R 0 h).val,(ray R 0 h).property.1,
    min_le_right _ _,by simp [ray]⟩
  let t : Ioo (-H.width) H.width := ⟨0,neg_lt_zero.mpr H.pos,H.pos⟩
  obtain ⟨a,ha,sub⟩ := R.collar
  have m : (t.val,(0:ℝ)) ∈ R.domain := sub ⟨t.property,le_rfl,ha⟩
  have e : R.chart (z,R.change (ray R 0 h)) = R.chart (z,⟨_,m⟩) := by
    rw [R.signed,H.center i (z,t) rfl,H.newEnd]
    exact (R.blockChart (z,u)).symm.trans (congrArg (T.disk i) (R.center (z,u) (by simp [u,ray])))
  have eq := congrArg (fun v => v.2.val) (R.emb.injective e)
  rw [ray_eq] at eq
  exact congrArg Prod.fst eq

lemma coord_mono (z : Rim k q) : StrictMonoOn (coord R) (Ioo (-R.radius) R.radius) := by
  have hr := R.pos.trans R.small
  have h0 : (0:ℝ) ∈ Ioo (-R.radius) R.radius := ⟨neg_lt_zero.mpr hr,hr⟩
  have c := (coord_cont R).continuousAt (isOpen_Ioo.mem_nhds h0)
  have hw : coord R 0 ∈ Ioo (-H.width) H.width := by
    rw [coord_zero R z]
    exact ⟨neg_lt_zero.mpr H.pos,H.pos⟩
  obtain ⟨t,⟨ht,hm⟩,lt⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem (isOpen_Ioo.mem_nhds h0)
      (c.preimage_mem_nhds (isOpen_Ioo.mem_nhds hw))))
      (show Iio 0 ∈ 𝓝[<] (0:ℝ) from self_mem_nhdsWithin))
  have neg : t < 0 := lt
  let u : quadrant R.radius := ⟨(ray R t (abs_lt.mpr ht)).val,
    (ray R t (abs_lt.mpr ht)).property.1,min_le_right _ _,le_min (neg_nonneg.mpr neg.le) le_rfl⟩
  have free : R.right (z,u) ∈ freeFace k q :=
    (R.rightFree _).mpr (min_eq_right (neg_nonneg.mpr neg.le))
  let w : Wall q k := (⟨_,free⟩,(R.right (z,u)).1)
  let a : Ioo (-H.width) H.width := ⟨_,hm⟩
  have m : (a.val,(0:ℝ)) ∈ R.domain := by
    change (coord R t,0) ∈ R.domain
    rw [← ray_eq R t (abs_lt.mpr ht)]
    exact Subtype.property _
  have le : coord R t ≤ 0 := by
    apply (H.sides i (z,a)).2.mp
    refine ⟨w,H.emb.injective ?_⟩
    rw [H.newEnd,← R.signed z a m]
    exact (R.blockChart (z,u)).trans (congrArg (fun v => R.chart (z,v))
      (Subtype.ext (ray_eq R t (abs_lt.mpr ht))))
  intro x hx y hy xy
  have sub : Icc (min x t) (max y 0) ⊆ Ioo (-R.radius) R.radius :=
    fun _ h => ⟨(lt_min hx.1 ht.1).trans_le h.1,h.2.trans_lt (max_lt hy.2 hr)⟩
  have l := min_le_right x t
  have r := le_max_right y (0:ℝ)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' ((l.trans neg.le).trans r)
      ((coord_cont R).mono sub) ((coord_inj R).mono sub) with f|f
  · exact f ⟨min_le_left _ _,xy.le.trans (le_max_left _ _)⟩
      ⟨(min_le_left _ _).trans xy.le,le_max_left _ _⟩ xy
  exact False.elim ((not_lt.mpr (le.trans (coord_zero R z).symm.le))
    (f ⟨l,neg.le.trans r⟩ ⟨l.trans neg.le,r⟩ neg))

lemma coord_plot (z : Rim k q) (w : s → ℝ) (x : s)
    (h : ∀ y, |w y| < R.radius) (side : (∀ y, w y ≤ 0) ∨ (∀ y, 0 ≤ w y)) :
    Good x w ↔ Good x (coord R ∘ w) := by
  let b := fun y => R.change (ray R (w y) (h y))
  let v := fun y => (z,b y)
  have zero : Good x (fun _ => (0:ℝ)) :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
  have eq : (fun y => (b y).val) = fun y => (coord R (w y),0) :=
    funext fun y => ray_eq R _ _
  have out : tests A s (R.chart ∘ v) x ↔ Good x (coord R ∘ w) := by
    refine (R.product _ n s v x rfl).symm.trans ((slice_plot b x z).trans ?_)
    change Good x (fun y => (b y).val) ↔ _
    rw [eq,goodPair,and_iff_left zero]
    rfl
  rcases side with l|r
  · let f : s → quadrant R.radius := fun y =>
      ⟨(ray R (w y) (h y)).val,(ray R (w y) (h y)).property.1,min_le_right _ _,
       le_min (neg_nonneg.mpr (l y)) le_rfl⟩
    let p := fun y => (z,f y)
    have e : T.disk i ∘ R.right ∘ p = R.chart ∘ v := funext fun y => R.blockChart (p y)
    rw [← e] at out
    refine Iff.trans ?_ ((R.rightProduct.2 _ n s p x rfl).trans
      ((free_test (H := H) _ x (fun y => (R.rightFree _).mpr
        (min_eq_right (neg_nonneg.mpr (l y))))).trans out))
    refine Iff.trans ?_ (slice_plot f x z).symm
    change _ ↔ Good x (fun y => (f y).val)
    rw [show (fun y => (f y).val) = fun y => (w y,0) from funext fun y =>
      Prod.ext (min_eq_left (l y)) (min_eq_right (neg_nonneg.mpr (l y))),goodPair,and_iff_left zero]
  · let f : s → leftHalf R.radius := fun y =>
      ⟨(ray R (w y) (h y)).val,(ray R (w y) (h y)).property.1,le_min (r y) le_rfl⟩
    let p := fun y => (z,f y)
    have e : T.cyl ∘ R.left ∘ p = R.chart ∘ v := funext fun y => R.oldChart (p y)
    have a : ∀ y, (R.left (p y)).2 = 1 := fun y => (R.leftFace _).mpr (min_eq_right (r y))
    have m : ∀ y, T.cyl (R.left (p y)) ∈ T.high := by
      intro y
      rw [R.oldChart]
      exact (R.edge _).mpr (edge R _ (min_le_right _ _) (min_le_right _ _))
    rw [← e] at out
    refine Iff.trans ?_ ((R.leftProduct.2 _ n s p x rfl).trans
      ((kept_test (H := H) (R.left ∘ p) x a m).trans out))
    refine Iff.trans ?_ (slice_plot f x z).symm
    change _ ↔ Good x (fun y => (f y).val)
    rw [show (fun y => (f y).val) = fun y => (0,-w y) from funext fun y =>
      Prod.ext (min_eq_right (r y)) (min_eq_left (neg_nonpos.mpr (r y))),goodPair,
      and_iff_right zero,goodNeg]

/-- The two restrictions need not have the same derivative at zero. -/
lemma coord_extension (z : Rim k q) (a b : ℝ) (ab : a < b)
    (ha : -R.radius < a) (hb : b < R.radius) (side : b ≤ 0 ∨ 0 ≤ a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ EqOn f (coord R) (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < deriv f t := by
  let J := Icc a b
  have sub : J ⊆ Ioo (-R.radius) R.radius :=
    fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have plots (n : ℕ) (s : Set (Euclidean n)) (p : s → J) (x : s) :
      ambient Subtype.val s p x ↔ ambient (coord R ∘ Subtype.val) s p x :=
    coord_plot R z (Subtype.val ∘ p) x (fun y => abs_lt.mpr (sub (p y).property))
      (side.imp (fun e y => (p y).property.2.trans e) (fun e y => e.trans (p y).property.1))
  obtain ⟨f,hf,ef⟩ := Radial.extendPlot (Subtype.val : J → ℝ) continuous_subtype_val
    Subtype.val_injective (coord R ∘ Subtype.val) (fun n s p x => (plots n s p x).mp)
  obtain ⟨g,hg,eg⟩ := Radial.extendPlot (coord R ∘ (Subtype.val : J → ℝ))
    (continuousOn_iff_continuous_domRestrict.mp ((coord_cont R).mono sub))
    (fun x y h => Subtype.ext (coord_inj R (sub x.property) (sub y.property) h))
    Subtype.val (fun n s p x => (plots n s p x).mpr)
  have e : EqOn f (coord R) J := fun x hx => ef ⟨x,hx⟩
  have eq : EqOn (g ∘ f) id J := fun x hx => by
    rw [Function.comp_apply,e hx]
    exact eg ⟨x,hx⟩
  refine ⟨f,hf,e,?_⟩
  intro t ht
  have u := uniqueDiffOn_Icc ab t ht
  have df := hf.differentiable (by simp) t
  have dh := (hg.differentiable (by simp) (f t)).hasDerivAt.comp t df.hasDerivAt
  have d := dh.hasDerivWithinAt.derivWithin u
  rw [derivWithin_congr eq (eq ht),derivWithin_id t J u] at d
  have mon : MonotoneOn f J := by
    intro x hx y hy h
    rw [e hx,e hy]
    exact (coord_mono R z).monotoneOn (sub hx) (sub hy) h
  have nn := mon.derivWithin_nonneg (x := t)
  rw [df.derivWithin u] at nn
  exact nn.lt_of_ne fun h => by rw [← h,mul_zero] at d; exact one_ne_zero d


structure Axis where
  j : OpenPartialHomeomorph ℝ ℝ
  zero : j 0 = 0
  base : (0:ℝ) ∈ j.source
  smooth : ContDiff ℝ ∞ j
  inverse : ContDiffOn ℝ ∞ j.symm j.target
  positive : 0 < deriv j 0
  sign : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ j t ↔ 0 ≤ t

lemma build_axis (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (hp : 0 < deriv f 0) :
    ∃ a : Axis, ⇑a.j = f := by
  have hd := ((hf.hasStrictDerivAt (x := 0) (by simp)).hasStrictFDerivAt_equiv hp.ne').hasFDerivAt
  have inj : Function.Injective (fderiv ℝ f 0) := by
    rw [hd.fderiv]
    exact ContinuousLinearEquiv.injective _
  obtain ⟨j,hj,e,hi⟩ := Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ _) inj
  refine ⟨⟨j,by rw [e,h0],hj,by rw [e]; exact hf,hi,by rw [e]; exact hp,?_⟩,e⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const (hf.continuous_deriv (by simp))).mem_nhds hp)
  have mon := strictMonoOn_of_deriv_pos (convex_ball (0:ℝ) r) hf.continuous.continuousOn
    (fun t ht => sub (interior_subset ht))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  rw [e]
  simpa only [h0] using mon.le_iff_le (Metric.mem_ball_self hr) ht

lemma axes (z : Rim k q) :
    ∃ a b : Axis, (∀ t ∈ Icc (-R.support) 0, a.j t = coord R t) ∧
      ∀ t ∈ Icc (-R.support) 0, b.j t = -coord R (-t) := by
  have h := R.pos.trans R.small
  obtain ⟨f,hf,ef,pf⟩ := coord_extension R z (-R.support) 0 (neg_lt_zero.mpr R.pos)
    (neg_lt_neg R.small) h (Or.inl le_rfl)
  obtain ⟨g,hg,eg,pg⟩ := coord_extension R z 0 R.support R.pos (neg_lt_zero.mpr h)
    R.small (Or.inr le_rfl)
  have l := right_mem_Icc.mpr (neg_nonpos.mpr R.pos.le)
  have r := left_mem_Icc.mpr R.pos.le
  obtain ⟨a,ea⟩ := build_axis f hf ((ef l).trans (coord_zero R z)) (pf 0 l)
  have dh := ((hg.differentiable (by simp) (-(0:ℝ))).hasDerivAt.neg.comp 0
    (hasDerivAt_id' (0:ℝ)).neg)
  obtain ⟨b,eb⟩ := build_axis (fun t => -g (-t)) (by fun_prop)
    (by rw [neg_zero,eg r,coord_zero R z,neg_zero])
    (by rw [show deriv (fun t => -g (-t)) 0 = _ from dh.deriv]; simpa using pg 0 r)
  refine ⟨a,b,fun t ht => by rw [ea,ef ht],fun t ht => ?_⟩
  rw [eb]
  exact congrArg Neg.neg (eg ⟨neg_nonneg.mpr ht.2,neg_le.mp ht.1⟩)

namespace Axis

def plane (a b : Axis) := a.j.prod b.j

lemma smooth_plane (a b : Axis) : ContDiff ℝ ∞ (a.plane b) :=
  (a.smooth.comp contDiff_fst).prodMk (b.smooth.comp contDiff_snd)

lemma plane_zero (a b : Axis) : a.plane b 0 = 0 := Prod.ext a.zero b.zero

lemma plane_test (a b : Axis) (p : s → Plane) (x : s)
    (h : ∀ y, p y ∈ (a.plane b).source) :
    Good x p ↔ Good x (a.plane b ∘ p) := by
  constructor
  · exact fun g => Radial.ambient_comp (i := id) g isOpen_univ (mem_univ _)
      (smooth_plane a b).contDiffOn
  intro g
  let j := a.plane b
  have hs : ContDiffOn ℝ ∞ j.symm j.target :=
    (a.inverse.comp contDiffOn_fst (fun _ h => h.1)).prodMk
      (b.inverse.comp contDiffOn_snd (fun _ h => h.2))
  have w : Good x (j.symm ∘ j ∘ p) :=
    Radial.ambient_comp (i := id) g j.open_target (j.map_source (h x)) hs
  rwa [show j.symm ∘ j ∘ p = p from funext fun y => j.left_inv (h y)] at w

end Axis

open RimPlane

/-- A change on a smaller three-quadrant patch, retaining the original
parametrization of both rays. The inverse plot test holds across the
interior joining line as well. -/
structure VertexChart (r : ℝ) where
  pos : 0 < r
  small : r < R.support
  map : angle r → R.domain
  emb : IsOpenEmbedding map
  boundary : ∀ p : angle r, p.val.1 ≤ 0 → p.val.2 ≤ 0 →
    ∀ u : angle R.radius, u.val = p.val → map p = R.change u
  plots : ∀ p : angle r, p.val ≠ 0 →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) map p

lemma adjusted_boundary (z : Rim k q) (a b : Axis)
    (ea : ∀ t ∈ Icc (-R.support) 0, a.j t = coord R t)
    (eb : ∀ t ∈ Icc (-R.support) 0, b.j t = -coord R (-t))
    (u : angle R.radius) (h : u.val ∈ square R.support)
    (l : u.val.1 ≤ 0) (r : u.val.2 ≤ 0) :
    flatten (a.plane b u.val) = (R.change u).val := by
  rcases u.property.2 with x|y
  · have e := le_antisymm l x
    have ht := u.property.1.2
    have m : |-u.val.2| < R.radius := by rwa [abs_neg]
    have eq : u = ray R (-u.val.2) m := by
      apply Subtype.ext
      change u.val = (min (-u.val.2) 0,min (- -u.val.2) 0)
      rw [min_eq_right (neg_nonneg.mpr r),neg_neg,min_eq_left r]
      exact Prod.ext e rfl
    have hb := eb u.val.2 ⟨(abs_lt.mp h.2).1.le,r⟩
    have v : a.plane b u.val = (0,-coord R (-u.val.2)) :=
      Prod.ext ((congrArg a.j e).trans a.zero) hb
    have nonpos : b.j u.val.2 ≤ 0 := by
      by_contra! hn
      have c : coord R (-u.val.2) < 0 := by linarith
      exact (not_lt.mpr ((coord_zero R z).symm.le.trans
        ((coord_mono R z).monotoneOn ⟨neg_lt_zero.mpr (R.pos.trans R.small),R.pos.trans R.small⟩
          (abs_lt.mp m) (neg_nonneg.mpr r)))) c
    rw [hb] at nonpos
    rw [v,show (R.change u).val = _ from (congrArg (fun t => (R.change t).val) eq).trans
      (ray_eq R _ _)]
    simp [flatten,Real.sqrt_sq_eq_abs,abs_of_nonneg (neg_nonpos.mp nonpos)]
  · have e := le_antisymm r y
    have m := u.property.1.1
    have eq : u = ray R u.val.1 m := by
      apply Subtype.ext
      change u.val = (min u.val.1 0,min (-u.val.1) 0)
      rw [min_eq_left l,min_eq_right (neg_nonneg.mpr l)]
      exact Prod.ext rfl e
    have ha := ea u.val.1 ⟨(abs_lt.mp h.1).1.le,l⟩
    have v : a.plane b u.val = (coord R u.val.1,0) :=
      Prod.ext ha ((congrArg b.j e).trans b.zero)
    have nonpos : coord R u.val.1 ≤ 0 :=
      ((coord_mono R z).monotoneOn (abs_lt.mp m)
        ⟨neg_lt_zero.mpr (R.pos.trans R.small),R.pos.trans R.small⟩ l).trans (coord_zero R z).le
    rw [v,show (R.change u).val = _ from (congrArg (fun t => (R.change t).val) eq).trans
      (ray_eq R _ _)]
    simp [flatten,Real.sqrt_sq_eq_abs,abs_of_nonpos nonpos]

lemma vertex_open {r : ℝ} (a b : Axis)
    (sub : square r ⊆ (a.plane b).source)
    (sign : ∀ p ∈ square r, (0 ≤ (a.plane b p).1 ∨ 0 ≤ (a.plane b p).2) ↔
      (0 ≤ p.1 ∨ 0 ≤ p.2))
    (f : angle r → R.domain) (eq : ∀ p, (f p).val = flatten (a.plane b p.val)) :
    IsOpenEmbedding f := by
  let j := a.plane b
  have cont : Continuous f := by
    rw [IsInducing.subtypeVal.continuous_iff]
    rw [show Subtype.val ∘ f = flatten ∘ j ∘ Subtype.val from funext eq]
    exact flatten_cont.comp ((a.smooth_plane b).continuous.comp continuous_subtype_val)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap cont
  · intro x y e
    have h := congrArg Subtype.val e
    rw [eq,eq] at h
    exact Subtype.ext (j.injOn (sub x.property.1) (sub y.property.1)
      (Function.LeftInverse.injective restore_flatten h))
  intro U hu
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  have os : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have o := j.isOpen_image_of_subset_source (os.inter hv) (inter_subset_left.trans sub)
  have e : f '' (Subtype.val ⁻¹' V) =
      (restore ∘ Subtype.val) ⁻¹' (j '' (square r ∩ V)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.val,⟨x.property.1,hx⟩,?_⟩
      rw [Function.comp_apply,eq,restore_flatten]
    · rintro ⟨x,⟨hx,hv⟩,e⟩
      have pos : 0 ≤ (flatten (j x)).2 := by
        rw [e,Function.comp_apply,flatten_restore _ (R.half y.property)]
        exact R.half y.property
      let p : angle r := ⟨x,hx,(sign _ hx).mp ((depth_iff _).mp pos)⟩
      refine ⟨p,hv,Subtype.ext ?_⟩
      rw [eq]
      change flatten (j x) = y.val
      rw [e,Function.comp_apply,flatten_restore _ (R.half y.property)]
  rw [e]
  exact o.preimage (restore_cont.comp continuous_subtype_val)

theorem vertex_models (z : Rim k q) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ V, VertexModel R r V := by
  obtain ⟨a,b,ea,eb⟩ := axes R z
  have pos_deriv (u : Axis) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < deriv u.j t :=
    (isOpen_lt continuous_const (u.smooth.continuous_deriv (by simp))).mem_nhds u.positive
  obtain ⟨ε,ep,ed⟩ := Metric.mem_nhds_iff.mp ((pos_deriv a).and (pos_deriv b))
  let j := a.plane b
  obtain ⟨O,o,e⟩ := R.openHalf
  have ho : (0:Plane) ∈ O := by
    obtain ⟨t,ht,m⟩ := R.collar
    have h : (0:Plane) ∈ R.domain := m ⟨⟨neg_lt_zero.mpr H.pos,H.pos⟩,le_rfl,ht⟩
    exact (show (0:Plane) ∈ O ∩ _ from e ▸ h).1
  have near : ∀ᶠ p : Plane in 𝓝 0, p ∈ j.source ∧ flatten (j p) ∈ O ∧
      ((0 ≤ (j p).1 ∨ 0 ≤ (j p).2) ↔ (0 ≤ p.1 ∨ 0 ≤ p.2)) := by
    have c := flatten_cont.comp (a.smooth_plane b).continuous
    have m : flatten (j 0) ∈ O := by rw [show j 0 = 0 from a.plane_zero b,show flatten 0 = 0 by simp [flatten]]; exact ho
    filter_upwards [j.open_source.mem_nhds (show (0:Plane) ∈ j.source from ⟨a.base,b.base⟩),
      c.continuousAt.preimage_mem_nhds (o.mem_nhds m),
      (continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.eventually a.sign,
      (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt.eventually b.sign]
      with p hp hm l r
    exact ⟨hp,hm,or_congr l r⟩
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds R.pos),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ep)] with r hr dr sr er
  have m (p : Plane) (hp : p ∈ square r) := small
    (show p ∈ Metric.ball (0:Plane) δ by
      rw [Metric.mem_ball,dist_zero_right]
      exact ((norm_square _ _).mp hp).trans dr)
  let f : angle r → R.domain := fun p => ⟨flatten (j p.val),by
    apply (congrArg (fun D : Set Plane => flatten (j p.val) ∈ D) e).mpr
    exact ⟨(m _ p.property.1).2.1,(depth_iff _).mpr ((m _ p.property.1).2.2.mpr p.property.2)⟩⟩
  refine ⟨f,hr,sr,vertex_open R a b (fun _ h => (m _ h).1)
    (fun _ h => (m _ h).2.2) f (fun _ => rfl),?_,?_,a.j,b.j,
    a.smooth,b.smooth,a.zero,b.zero,?_,fun _ => rfl⟩
  case refine_3 =>
    intro t ht
    apply ed
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (abs_lt.mpr ht).trans er
  · intro p l v u hu
    have su : u.val ∈ square R.support := by
      rw [hu]
      exact ⟨p.property.1.1.trans sr,p.property.1.2.trans sr⟩
    apply Subtype.ext
    change flatten (j p.val) = _
    rw [← hu]
    exact adjusted_boundary R z a b ea eb _ su (hu.symm ▸ l) (hu.symm ▸ v)
  intro p hp n s g x hx
  subst p
  have ne : j (g x).val ≠ 0 := fun h => hp
    (j.injOn (m _ (g x).property.1).1 ⟨a.base,b.base⟩ (h.trans (a.plane_zero b).symm))
  exact (a.plane_test b (Subtype.val ∘ g) x (fun y => (m _ (g y).property.1).1)).trans
    (good_flatten x _ ne)

theorem vertex_charts (z : Rim k q) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (VertexChart R r) := by
  filter_upwards [vertex_models R z] with r h
  obtain ⟨V,hr,sr,emb,bd,plots,_⟩ := h
  exact ⟨⟨hr,sr,V,emb,bd,plots⟩⟩

/-- A closed local homeomorphism with a singleton fiber over a connected target
is already invertible if the source is connected. -/
lemma bijective_of_one_fiber {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [PreconnectedSpace Y] [TopologicalSpace Z] [PreconnectedSpace Z]
    {f : Y → Z} (loc : IsLocalHomeomorph f) (cl : IsClosedMap f)
    (base : ∃ x, ∀ y, f y = f x → y = x) : Function.Bijective f := by
  obtain ⟨x,hx⟩ := base
  let U := {t | ∀ y, f y = f t → y = t}
  have o : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨V,hv,m,inj⟩ := loc.isLocallyInjective t
    have b : f t ∉ f '' Vᶜ := by
      rintro ⟨y,hy,e⟩
      exact hy ((ht y e).symm ▸ m)
    filter_upwards [hv.mem_nhds m,loc.continuous.continuousAt.preimage_mem_nhds
      ((cl _ hv.isClosed_compl).isOpen_compl.mem_nhds b)] with p hp hn
    exact fun y e => inj (by_contra fun hy => hn ⟨y,hy,e⟩) hp e
  have c : IsClosed U := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨y,e,ne⟩ := not_forall.mp ht |>.imp fun _ => not_imp.mp
    obtain ⟨V,W,hv,hw,hy,hh,d⟩ := t2_separation ne
    have m : f t ∈ f '' V := ⟨y,hy,e⟩
    filter_upwards [hw.mem_nhds hh,loc.continuous.continuousAt.preimage_mem_nhds
      ((loc.isOpenMap V hv).mem_nhds m)] with p hp h
    obtain ⟨q,hq,eq⟩ := h
    exact fun bad => disjoint_left.mp d hq ((bad q eq).symm ▸ hp)
  have all : U = univ := IsClopen.eq_univ ⟨c,o⟩ ⟨x,hx⟩
  have onto : range f = univ := IsClopen.eq_univ ⟨cl.isClosed_range,
    loc.isOpenMap.isOpen_range⟩ ⟨_,mem_range_self x⟩
  exact ⟨fun a b e => (show b ∈ U by rw [all]; trivial) a e,range_eq_univ.mp onto⟩

lemma compact_change_closed {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] (e : Y ≃ₜ Z) {f : Y → Z} (cf : Continuous f)
    {K : Set Y} (hc : IsCompact K) (off : ∀ y ∉ K, f y = e y) : IsClosedMap f := by
  intro S hS
  have c := ((hc.inter_right hS).image cf).isClosed
  have eq : f '' S = f '' (K ∩ S) ∪ e '' (S ∩ {x | f x = e x}) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases h : x ∈ K
      · exact Or.inl ⟨x,⟨h,hx⟩,rfl⟩
      exact Or.inr ⟨x,⟨hx,off x h⟩,(off x h).symm⟩
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨x,hx.2,rfl⟩
    exact ⟨x,hx.1,hx.2⟩
  rw [eq]
  exact c.union (e.isClosedMap _ (hS.inter (isClosed_eq cf e.continuous)))

lemma angle_connected {r : ℝ} (hr : 0 < r) : PreconnectedSpace (angle r) := by
  have eq : angle r = (Ico 0 r ×ˢ Ioo (-r) r) ∪ (Ioo (-r) r ×ˢ Ico 0 r) := by
    ext ⟨a,b⟩
    simp only [angle,square,mem_ofPred_eq,mem_union,mem_prod,mem_Ico,mem_Ioo,abs_lt]
    constructor
    · rintro ⟨⟨ha,hb⟩,h|h⟩
      · exact Or.inl ⟨⟨h,ha.2⟩,hb⟩
      exact Or.inr ⟨ha,h,hb.2⟩
    rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨⟨⟨(neg_lt_zero.mpr hr).trans_le ha.1,ha.2⟩,hb⟩,Or.inl ha.1⟩
    exact ⟨⟨ha,(neg_lt_zero.mpr hr).trans_le hb.1,hb.2⟩,Or.inr hb.1⟩
  rw [← isPreconnected_iff_preconnectedSpace,eq]
  exact IsPreconnected.union (0,0) ⟨⟨le_rfl,hr⟩,neg_lt_zero.mpr hr,hr⟩
    ⟨⟨neg_lt_zero.mpr hr,hr⟩,le_rfl,hr⟩ (isPreconnected_Ico.prod isPreconnected_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ico)

lemma angle_escapes {r : ℝ} (hr : 0 < r) {K : Set (angle r)} (h : IsCompact K) :
    ∃ p, p ∉ K := by
  by_contra! all
  let u : angle r := ⟨0,by simp [square,hr],Or.inl le_rfl⟩
  obtain ⟨p,_,max⟩ := h.exists_isMaxOn ⟨u,all _⟩ (continuous_subtype_val.norm.continuousOn)
  obtain ⟨b,lo,hi⟩ := exists_between ((norm_square _ _).mp p.property.1)
  have hb := (norm_nonneg _).trans_lt lo
  let q : angle r := ⟨(b,0),⟨by rw [abs_of_pos hb]; exact hi,by rwa [abs_zero]⟩,Or.inl hb.le⟩
  have le : ‖q.val‖ ≤ ‖p.val‖ := max (all q)
  have l : b ≤ ‖q.val‖ := (le_abs_self b).trans (norm_fst_le q.val)
  exact lo.not_ge (l.trans le)

theorem plane_bijective {K : Set (angle R.radius)} (hc : IsCompact K)
    {f : angle R.radius → R.domain} (loc : IsLocalHomeomorph f)
    (off : ∀ p ∉ K, f p = R.change p) : Function.Bijective f := by
  have hr := R.pos.trans R.small
  let := angle_connected hr
  let : PreconnectedSpace R.domain := by
    rw [preconnectedSpace_iff_univ,← Set.image_univ_of_surjective R.change.surjective]
    exact isPreconnected_univ.image _ R.change.continuous.continuousOn
  apply bijective_of_one_fiber loc (compact_change_closed R.change loc.continuous hc off)
  obtain ⟨p,hp⟩ := angle_escapes hr (hc.union (hc.image
    (R.change.symm.continuous.comp loc.continuous)))
  refine ⟨p,fun y e => ?_⟩
  rw [off p (fun h => hp (Or.inl h))] at e
  by_cases h : y ∈ K
  · exact False.elim (hp (Or.inr ⟨y,h,by rw [Function.comp_apply,e,Homeomorph.symm_apply_apply]⟩))
  exact R.change.injective ((off y h).symm.trans e)

lemma support_eq [T2Space X] (C : AttachmentCharts T) (j : Fin m) :
    support C j = commonSupport C j := by
  unfold support commonSupport
  rw [RadialTurn.block_range]

theorem local_plane_data :
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m), 0 < k → 0 < q →
    ∃ (δ : ℝ) (K : Set (angle (C.rimChart j).radius)),
      (C.rimChart j).support < δ ∧ δ < (C.rimChart j).radius ∧
      AdmissibleSupport C E j K ∧ K ⊆ {p | ‖p.val‖ < δ} ∧
      (∀ p : leftHalf (C.rimChart j).radius, ‖p.val‖ ≤ δ → il p ∉ commonSupport C j →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart j).change ∘ il) p) ∧
      (∀ p : quadrant (C.rimChart j).radius, ‖p.val‖ ≤ δ → ir p ∉ commonSupport C j →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart j).change ∘ ir) p) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ V, VertexModel (C.rimChart j) r V := by
  intro X _ _ d k q m A S T C E j hk hq
  have sphere (n : ℕ) (hn : 0 < n) : Nonempty (HandleData.Sphere n) :=
    ⟨⟨EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  obtain ⟨x⟩ := sphere k hk
  obtain ⟨y⟩ := sphere q hq
  let z : Rim k q := (x,y)
  obtain ⟨δ,lo,hi,left,right⟩ := regular_outside C j z
  obtain ⟨L,sub⟩ := patches_in C E j δ lo
  refine ⟨δ,L.K,lo,hi,⟨L.compact,?_,L.inside⟩,sub,?_,?_,vertex_models _ z⟩
  · rw [← support_eq]
    exact L.room
  · rw [← support_eq]
    exact left
  · rw [← support_eq]
    exact fun p _ => right p

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
