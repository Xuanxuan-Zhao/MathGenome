import Mathlib.Topology.Baire.Lemmas
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDualFaces
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLowerSubdivision
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter
namespace A056.Geometry.Delaunay
open private bis plane onLift distGap gap member projectHull π₁ projectFace lowerIsFace sites from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLowerSubdivision
open private eq_of_active_subset from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
variable {P S T : Set (E 2)} {x y p q : E 2}

private lemma dimPlane : Module.finrank ℝ (E 2) = 2 := by simp [E]

private lemma dimLe (S : Set (E 2)) : affineDim S ≤ 2 :=
  (Submodule.finrank_le _).trans_eq dimPlane

private lemma dimHull (S : Set (E 2)) : affineDim (convexHull ℝ S) = affineDim S := by
  rw [affineDim, affineSpan_convexHull]; rfl

private lemma dimFull : affineDim S = 2 ↔ vectorSpan ℝ S = ⊤ := by
  rw [affineDim, direction_affineSpan]
  exact ⟨fun h => Submodule.eq_top_of_finrank_eq (h.trans dimPlane.symm),
    fun h => by rw [h, finrank_top, dimPlane]⟩

private lemma dimOfNoncol (hn : ¬ Collinear ℝ S) : affineDim S = 2 := by
  refine le_antisymm (dimLe _) ?_
  rw [affineDim, direction_affineSpan]
  exact Nat.lt_of_not_ge (mt collinear_iff_finrank_le_one.mpr hn)

private lemma dimCard (h : Admissible P) (hs : S ⊆ P) (hn : S.Nonempty) :
    affineDim S = 2 ↔ 3 ≤ S.ncard := by
  have hf := h.1.subset hs
  constructor
  · intro e
    let _ := hf.fintype
    let _ := hn.to_subtype
    have hl := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : S → E 2)
    rw [Subtype.range_val, fintypeCard_eq_ncard] at hl
    rw [affineDim, direction_affineSpan] at e
    rwa [e] at hl
  · intro hc
    obtain ⟨a,b,c,ha,hb,hc',ab,ac,bc⟩ := (two_lt_ncard_iff hf).mp hc
    exact dimOfNoncol fun col => h.2.2 a (hs ha) b (hs hb) c (hs hc') ab ac bc
      (col.subset (by exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc'))))

private lemma nearSub : nearestSites P x ⊆ P := fun _ h => h.1

private lemma nearNE (h : Admissible P) (x : E 2) : (nearestSites P x).Nonempty := by
  have hx := (cells h).2.1.symm ▸ (mem_univ x) -- use cover
  simpa only [mem_iUnion, exists_prop, nearestSites, Set.Nonempty, mem_ofPred_eq] using hx

private def normal (p : E 2) (q : P) := q.val - p
private def bound (p : E 2) (q : P) := (‖q.val‖^2 - ‖p‖^2)/2

private lemma rows [Finite P] (p : E 2) :
    cell P p = rowPolyhedron (normal p : P → _) (bound p) := by
  ext x
  simp only [cell, rowPolyhedron, mem_ofPred_eq, Subtype.forall, bis, normal, bound]

private lemma active [Finite P] (hp : p ∈ nearestSites P x) (q : P) :
    q ∈ activeIndices (normal p) (bound p) x ↔ q.val ∈ nearestSites P x := by
  have aux : ‖x-q.val‖ ≤ ‖x-p‖ ↔ bound p q ≤ ⟪normal p q,x⟫ := by
    rw [bis, normal, bound, inner_sub_left, inner_sub_left]
    constructor <;> intro he <;> linarith
  constructor
  · intro he
    exact ⟨q.property, fun r hr => (aux.mpr (ge_of_eq he)).trans (hp.2 r hr)⟩
  · intro hq
    exact le_antisymm ((bis _ _ _).mp (hp.2 _ q.property)) (aux.mp (hq.2 _ hp.1))

private lemma cellVertex (h : Admissible P) (hp : p ∈ nearestSites P x) :
    x ∈ (cell P p).extremePoints ℝ ↔ 3 ≤ (nearestSites P x).ncard := by
  let _ := h.1.fintype
  have hd : affineDirection (cell P p) = ⊤ := by
    rw [affineDirection, ((cells h).1 p hp.1).2.1.interior_nonempty_iff_affineSpan_eq_top.mp
      ⟨p, (cells h).1 p hp.1 |>.2.2⟩, AffineSubspace.direction_top]
  have hx := hp.2
  rw [rows] at hx hd ⊢
  rw [vertex_iff_active_kernel hx, hd, ← dimCard h nearSub ⟨p,hp⟩, dimFull,
    ← Submodule.orthogonal_eq_bot_iff, vectorSpan_eq_span_vsub_set_right ℝ hp]
  conv_rhs => rw [← SetLike.coe_set_eq]
  apply iff_of_eq
  congr 1
  · ext v
    rw [Set.mem_ofPred_eq, iff_true_intro Submodule.mem_top, true_and, SetLike.mem_coe, Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨q,hq,rfl⟩ := hw
        exact hv ⟨q,hq.1⟩ ((active hp _).mpr hq)
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul a b _ hb => rw [real_inner_smul_left,hb,mul_zero]
    · intro hv q hq
      exact hv _ (Submodule.subset_span ⟨q.val,(active hp q).mp hq,rfl⟩)

theorem vertexCriterion (h : Admissible P) (x : E 2) :
    (x ∈ voronoiVertices P ↔ 3 ≤ (nearestSites P x).ncard) ∧
    ∀ p ∈ P, x ∈ (cell P p).extremePoints ℝ ↔
      p ∈ nearestSites P x ∧ 3 ≤ (nearestSites P x).ncard := by
  refine ⟨⟨?_,?_⟩, fun p hp => ⟨fun he =>
    ⟨⟨hp,he.1⟩, (cellVertex h ⟨hp,he.1⟩).mp he⟩, fun he =>
      (cellVertex h he.1).mpr he.2⟩⟩
  · rintro ⟨p,hp,he⟩
    exact (cellVertex h ⟨hp,he.1⟩).mp he
  · intro hc
    obtain ⟨p,hp⟩ := nearNE h x
    exact ⟨p,hp.1,(cellVertex h hp).mpr hc⟩

private lemma centerUnique (h : Admissible P) (hx : x ∈ voronoiVertices P)
    (e : nearestSites P x = nearestSites P y) : x = y := by
  let _ := h.1.fintype
  obtain ⟨p,hp,he⟩ := hx
  have hpx : p ∈ nearestSites P x := ⟨hp,he.1⟩
  have hpy := e.subset hpx
  have fx := hpx.2
  have fy := hpy.2
  rw [rows] at fx fy he
  exact (eq_of_active_subset fx fy ((vertex_iff_active_kernel fx).mp he)
    (fun q hq => (active hpy q).mpr (e.subset ((active hpx q).mp hq)))).symm

private lemma nearFace (h : Admissible P) (x : E 2) :
    convexHull ℝ (nearestSites P x) ∈ subdivision P := by
  obtain ⟨p,hp⟩ := nearNE h x
  let b := ‖x-p‖^2-‖x‖^2
  have hs := plane (P := P) x ‖x-p‖ fun q hq =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hp.2 q hq)
  have hn : (contact P x b).Nonempty := by
    refine ⟨liftSite p,onLift hp.1,sub_eq_zero.mp (show gap x b (liftSite p) = 0 from ?_)⟩
    rw [distGap]
    dsimp [b]
    ring
  have hm := member (P := P) (F := contact P x b) ⟨hn,x,b,hs,rfl⟩
  rw [(contacts h x b hs hn).2] at hm
  rwa [← projectHull]

private lemma faceSites {C : Set (Set (E 2))} (hc : IsPolytopeComplex C)
    (hs : S ∈ C) : complexVertices C ∩ S = S.extremePoints ℝ := by
  ext p
  constructor
  · rintro ⟨hp,hps⟩
    have e : S ∩ {p} = {p} := inter_eq_right.mpr (singleton_subset_iff.mpr hps)
    have hf := hc.2.2.2 S hs {p} hp
    rw [e] at hf
    exact ⟨hps, fun _ hy _ hz hi =>
      (hf.resolve_left (singleton_ne_empty p)).1.2.left_mem_of_mem_openSegment hy hz
        (mem_singleton p) hi⟩
  · intro he
    refine ⟨hc.2.2.1 S hs {p} ⟨convex_singleton _,singleton_subset_iff.mpr he.1,?_⟩
      (singleton_nonempty p),he.1⟩
    rintro a ha b hb _ (rfl : _ = p) hi
    exact he.2 ha hb hi

private lemma incidence (h : Admissible P) (x : E 2) :
    (convexHull ℝ (nearestSites P x)).extremePoints ℝ = nearestSites P x ∧
    P ∩ convexHull ℝ (nearestSites P x) = nearestSites P x := by
  obtain ⟨hc,_,hv⟩ := lowerComplex h
  have e := faceSites hc (nearFace h x)
  rw [hv] at e
  have eq := Subset.antisymm (extremePoints_convexHull_subset (𝕜 := ℝ)
    (A := nearestSites P x)) (e ▸ (subset_inter nearSub (subset_convexHull ℝ _)))
  exact ⟨eq,e.trans eq⟩

private lemma fullEq (hf : IsFace S T) (hc : Convex ℝ S) (hn : T.Nonempty)
    (hd : affineDim T = 2) : T = S := by
  by_contra e
  exact (not_lt_of_ge ((dimLe S).trans_eq hd.symm)) (hf.dim_lt hc hn e)

private lemma fullRepresentation (h : Admissible P) (hs : S ∈ subdivision P)
    (hd : affineDim S = 2) : ∃ x ∈ voronoiVertices P, convexHull ℝ (nearestSites P x) = S := by
  have hn := ((lowerComplex h).1.2.1 S hs).2
  obtain ⟨F,G,hf,hg,_,rfl⟩ := hs
  have hr : IsFace F F := ⟨(lowerIsFace hf).1,IsExtreme.rfl⟩
  have e := fullEq (projectFace hf hr hg) (hr.1.linear_image _) hn hd
  obtain ⟨nf,x,b,hs,rfl⟩ := hf
  rw [(contacts h x b hs nf).2] at e
  have eq := (projectHull (nearestSites P x)).symm.trans e.symm
  refine ⟨x,(vertexCriterion h x).1.mpr ((dimCard h nearSub (nearNE h x)).mp ?_),eq⟩
  rw [← dimHull, eq]
  exact hd

theorem dualFaces (h : Admissible P) :
    Set.BijOn (fun x => convexHull ℝ (nearestSites P x)) (voronoiVertices P)
      {F ∈ subdivision P | affineDim F = 2} ∧
    ∀ x ∈ voronoiVertices P,
      (convexHull ℝ (nearestSites P x)).extremePoints ℝ = nearestSites P x ∧
      P ∩ convexHull ℝ (nearestSites P x) = nearestSites P x := by
  refine ⟨⟨fun x hx => ⟨nearFace h x,?_⟩,?_,fun S hs => fullRepresentation h hs.1 hs.2⟩,
    fun x _ => incidence h x⟩
  · exact (dimHull _).trans ((dimCard h nearSub (nearNE h x)).mpr
      ((vertexCriterion h x).1.mp hx))
  · intro x hx y _ e
    exact centerUnique h hx ((incidence h x).1.symm.trans
      ((congrArg (fun S : Set (E 2) => S.extremePoints ℝ) e).trans (incidence h y).1))

private lemma circleNear {r : ℝ} (hr : ∀ p ∈ P, r ≤ ‖x-p‖)
    (hn : {p ∈ P | ‖x-p‖ = r}.Nonempty) :
    nearestSites P x = {p ∈ P | ‖x-p‖ = r} := by
  obtain ⟨p,hp,ep⟩ := hn
  ext q
  exact ⟨fun hq => ⟨hq.1,le_antisymm ((hq.2 p hp).trans_eq ep) (hr q hq.1)⟩,
    fun hq => ⟨hq.1,fun a ha => hq.2.trans_le (hr a ha)⟩⟩

private lemma radius (h : Admissible P) (x : E 2) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ p ∈ P, r ≤ ‖x-p‖) ∧
      nearestSites P x = {p ∈ P | ‖x-p‖ = r} := by
  obtain ⟨p,hp,hx⟩ := nearNE h x
  exact ⟨_,norm_nonneg _,hx,circleNear hx ⟨p,hp,rfl⟩⟩

theorem emptyCircle (h : Admissible P) (F : Set (E 2)) :
    (F ∈ subdivision P ∧ affineDim F = 2) ↔
      ∃ (x : E 2) (r : ℝ), 0 < r ∧ (∀ p ∈ P, r ≤ ‖x-p‖) ∧
        3 ≤ {p ∈ P | ‖x-p‖ = r}.ncard ∧ F = convexHull ℝ {p ∈ P | ‖x-p‖ = r} := by
  constructor
  · rintro ⟨hs,hd⟩
    obtain ⟨x,hx,rfl⟩ := fullRepresentation h hs hd
    obtain ⟨r,hr,hl,e⟩ := radius h x
    have hc := (vertexCriterion h x).1.mp hx
    rw [e] at hc ⊢
    refine ⟨x,r,hr.lt_of_ne ?_,hl,hc,rfl⟩
    rintro rfl
    obtain ⟨a,b,_,ha,hb,_,ne,_⟩ := (two_lt_ncard_iff (h.1.sep _)).mp hc
    exact ne ((sub_eq_zero.mp (norm_eq_zero.mp ha.2)).symm.trans
      (sub_eq_zero.mp (norm_eq_zero.mp hb.2)))
  · rintro ⟨x,r,_,hl,hc,rfl⟩
    have e := circleNear hl (Set.nonempty_of_ncard_ne_zero (by omega :
      {p ∈ P | ‖x-p‖ = r}.ncard ≠ 0))
    rw [← e] at hc ⊢
    exact (dualFaces h).1.1 ((vertexCriterion h x).1.mpr hc)

variable {C D : Set (Set (E 2))}

private lemma fullInterior (h : Admissible P) : (interior (convexHull ℝ P)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
    ((sites h).mono (subset_affineSpan ℝ _)) le_top
  rw [direction_affineSpan, AffineSubspace.direction_top]
  exact dimFull.mp (dimOfNoncol h.2.1)

/-- The finite union of the lower dimensional cells cannot cover any open
part of the hull. Closedness of the other cells then gives boundary coverage. -/
private lemma fullCover (h : Admissible P) (hc : IsPolytopeComplex C)
    (hs : complexSupport C = convexHull ℝ P) :
    convexHull ℝ P ⊆ ⋃₀ {S ∈ C | affineDim S = 2} := by
  let A := {S ∈ C | affineDim S = 2}
  let B := {S ∈ C | affineDim S ≠ 2}
  have closed (S) (hS : S ∈ C) := (hc.2.1 S hS).1.1.isClosed
  have ca : IsClosed (⋃₀ A) := (hc.1.sep _).isClosed_sUnion fun s hs => closed s hs.1
  have eb : interior (⋃₀ B) = ∅ := by
    refine interior_sUnion_eq_empty_of_isClosed (fun s hs => closed s hs.1)
      (hc.1.sep _).countable ?_
    rintro s ⟨hm,hd⟩
    apply (closed s hm).isNowhereDense_iff.mpr
    by_contra! hn
    have eq := (hc.2.1 s hm).1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp hn
    apply hd
    rw [affineDim,eq,AffineSubspace.direction_top,finrank_top,dimPlane]
  have sub : interior (convexHull ℝ P) \ ⋃₀ A ⊆ ⋃₀ B := by
    rintro x ⟨hx,ha⟩
    have he := interior_subset hx
    rw [← hs] at he
    obtain ⟨s,hm,hx⟩ := mem_sUnion.mp he
    exact mem_sUnion.mpr ⟨s,⟨hm,fun hd => ha (mem_sUnion.mpr ⟨s,⟨hm,hd⟩,hx⟩)⟩,hx⟩
  have hi : interior (convexHull ℝ P) ⊆ ⋃₀ A := by
    intro x hx
    by_contra ha
    have he := (isOpen_interior.sdiff ca).subset_interior_iff.mpr sub
      (show x ∈ interior (convexHull ℝ P) \ ⋃₀ A from ⟨hx,ha⟩)
    rw [eb] at he
    exact he
  have hl := closure_minimal hi ca
  rw [(convex_convexHull ℝ P).closure_interior_eq_closure_of_nonempty_interior
    (fullInterior h)] at hl
  exact subset_closure.trans hl

private lemma faceAbove (hc : IsPolytopeComplex C) (hs : S ∈ C)
    (hd : D ⊆ C) (cover : S ⊆ ⋃₀ D) : ∃ T ∈ D, IsFace T S := by
  obtain ⟨hp,hn⟩ := hc.2.1 S hs
  obtain ⟨x,hx⟩ := relativeInterior_nonempty S hp.1.convex hn
  obtain ⟨T,ht,hy⟩ := mem_sUnion.mp (cover (intrinsicInterior_subset hx))
  have hx' : x ∈ S ∩ T := ⟨intrinsicInterior_subset hx,hy⟩
  obtain ⟨hf,hg⟩ := (hc.2.2.2 S hs T (hd ht)).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hx'⟩)
  have hr : IsFace S S := ⟨hp.1.convex,IsExtreme.rfl⟩
  have e := Subset.antisymm inter_subset_left (hr.subset_of_intrinsicInterior_mem hf hx hx')
  rw [e] at hg
  exact ⟨T,ht,hg⟩

private lemma fullAbove (h : Admissible P) (hc : IsPolytopeComplex C)
    (hu : complexSupport C = convexHull ℝ P) (hs : S ∈ C) :
    ∃ T ∈ C, affineDim T = 2 ∧ IsFace T S := by
  have sub : S ⊆ complexSupport C := subset_sUnion_of_mem hs
  rw [hu] at sub
  obtain ⟨T,ht,hf⟩ := faceAbove hc hs (fun _ hm => hm.1) (sub.trans (fullCover h hc hu))
  exact ⟨T,ht.1,ht.2,hf⟩

private lemma extremeData (hc : IsPolytopeComplex C) (hv : complexVertices C = P)
    (hs : S ∈ C) :
    S.extremePoints ℝ ⊆ P ∧ (S.extremePoints ℝ).Nonempty ∧
      S = convexHull ℝ (S.extremePoints ℝ) := by
  obtain ⟨hp,hn⟩ := hc.2.1 S hs
  have e := polytope_eq_convexHull_vertices hp hn
  refine ⟨by rw [← faceSites hc hs,hv]; exact inter_subset_left,?_,e⟩
  by_contra! hem
  rw [hem,convexHull_empty] at e
  exact hn.ne_empty e

private lemma triangleIndependent (h : Admissible P)
    (h4 : ∀ (x : E 2) (r : ℝ), {p ∈ P | ‖x-p‖ = r}.ncard ≤ 3)
    (hx : x ∈ voronoiVertices P) :
    AffineIndependent ℝ (fun p : nearestSites P x => (p : E 2)) := by
  obtain ⟨r,_,_,e⟩ := radius h x
  have hu := h4 x r
  rw [← e] at hu
  have hl := (vertexCriterion h x).1.mp hx
  let _ := (h.1.subset (nearSub (P := P) (x := x))).fintype
  have hc : Fintype.card (nearestSites P x) = 2+1 :=
    by rw [fintypeCard_eq_ncard]; exact le_antisymm hu hl
  apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ
    (Subtype.val : nearestSites P x → E 2) hc).mpr
  rw [Subtype.range_val, ← direction_affineSpan]
  exact (dimCard h nearSub (nearNE h x)).mpr hl

private lemma complexEq (hc : IsPolytopeComplex C) (hd : IsPolytopeComplex D)
    (hu : complexSupport C = complexSupport D) (hs : C ⊆ D) : C = D := by
  apply Subset.antisymm hs
  intro S hm
  have sub : S ⊆ complexSupport D := subset_sUnion_of_mem hm
  rw [← hu] at sub
  obtain ⟨T,ht,hf⟩ := faceAbove hd hm hs sub
  exact hc.2.2.1 T ht S hf (hd.2.1 S hm).2

theorem uniqueTriangulation (h : Admissible P)
    (h4 : ∀ (x : E 2) (r : ℝ), {p ∈ P | ‖x-p‖ = r}.ncard ≤ 3) :
    let good := fun C : Set (Set (E 2)) =>
      IsTriangulation C (convexHull ℝ P) ∧ complexVertices C = P ∧
        ∀ F ∈ C, affineDim F = 2 → ∃ (x : E 2) (r : ℝ),
          (∀ p ∈ F.extremePoints ℝ, ‖x-p‖ = r) ∧ ∀ p ∈ P, r ≤ ‖x-p‖
    good (subdivision P) ∧ ∀ C, good C → C = subdivision P := by
  obtain ⟨hc,hu,hv⟩ := lowerComplex h
  refine ⟨⟨⟨hc,?_,hu⟩,hv,?_⟩,?_⟩
  · intro S hs
    obtain ⟨T,ht,hd,hf⟩ := fullAbove h hc hu hs
    obtain ⟨x,hx,rfl⟩ := fullRepresentation h ht hd
    obtain ⟨sub,ne,e⟩ := extremeData hc hv hs
    refine ⟨_,h.1.subset sub,ne,(triangleIndependent h h4 hx).mono ?_,e⟩
    rw [← (incidence h x).1]
    exact hf.2.extremePoints_subset_extremePoints
  · intro S hs hd
    obtain ⟨x,hx,rfl⟩ := fullRepresentation h hs hd
    obtain ⟨r,_,hl,e⟩ := radius h x
    refine ⟨x,r,?_,hl⟩
    rw [(incidence h x).1,e]
    exact fun _ hp => hp.2
  · rintro D ⟨⟨hd,_,hdU⟩,hdV,hem⟩
    apply complexEq hd hc (hdU.trans hu.symm)
    intro S hs
    obtain ⟨T,ht,dim,hf⟩ := fullAbove h hd hdU hs
    suffices hm : T ∈ subdivision P from hc.2.2.1 T hm S hf (hd.2.1 S hs).2
    obtain ⟨x,r,he,hl⟩ := hem T ht dim
    obtain ⟨sub,ne,e⟩ := extremeData hd hdV ht
    have hdim : affineDim (T.extremePoints ℝ) = 2 :=
      (dimHull _).symm.trans ((congrArg affineDim e.symm).trans dim)
    have card := (dimCard h sub ne).mp hdim
    have incl : T.extremePoints ℝ ⊆ {p ∈ P | ‖x-p‖ = r} :=
      fun p hp => ⟨sub hp, he p hp⟩
    have eq := eq_of_subset_of_ncard_le incl ((h4 x r).trans card) (h.1.sep _)
    have en := circleNear hl (ne.mono incl)
    rw [e,eq,← en]
    exact nearFace h x

end A056.Geometry.Delaunay
