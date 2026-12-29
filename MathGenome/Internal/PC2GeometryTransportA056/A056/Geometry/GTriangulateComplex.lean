import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GComplexData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Analysis.Convex.Join

open scoped RealInnerProductSpace
open private step from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
open private mem_openSegment_extension from MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.RelativeInteriorSegments
universe u
namespace A056.Geometry.Pulling
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P F G S T : Set V} {v x y z : V} {C : Set (Set V)} {r : V → V → Prop}

omit [FiniteDimensional ℝ V] in
theorem last_unique (ne : x ≠ v) (h : Last P v x y) (k : Last P v x z) : y = z := by
  obtain ⟨a, ha, ea⟩ := (mem_segment_iff_wbtw.mp h.2.1).right_mem_image_Ici_of_left_ne ne.symm
  obtain ⟨b, hb, eb⟩ := (mem_segment_iff_wbtw.mp k.2.1).right_mem_image_Ici_of_left_ne ne.symm
  have cmp : Wbtw ℝ v y z ∨ Wbtw ℝ v z y := by
    rw [← ea, ← eb]
    exact wbtw_or_wbtw_smul_vadd_of_nonneg v (x -ᵥ v) (zero_le_one.trans ha) (zero_le_one.trans hb)
  exact cmp.elim (fun e => (h.2.2 z k.1 (mem_segment_iff_wbtw.mpr e)).symm)
    (fun e => k.2.2 y h.1 (mem_segment_iff_wbtw.mpr e))

omit [FiniteDimensional ℝ V] in
theorem last_face (hv : v ∈ P) (hf : IsFace P F) (ho : v ∉ F)
    (hy : y ∈ F) (hs : x ∈ segment ℝ v y) : Last P v x y := by
  refine ⟨hf.2.subset hy, hs, ?_⟩
  intro z hz he
  rw [← insert_endpoints_openSegment] at he
  rcases he with e|e|e
  · exact (ho (e ▸ hy)).elim
  · exact e.symm
  · exact (ho (hf.2.left_mem_of_mem_openSegment hv hz hy e)).elim

theorem last_exists (hp : IsPolytope P) (hx : x ∈ P) :
    ∃ y, Last P v x y := by
  let A := {z : V | dist v x + dist x z = dist v z}
  have ha (z : V) : z ∈ A ↔ Wbtw ℝ v x z := dist_add_dist_eq_iff
  have hc : IsCompact (P ∩ A) := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩).inter_right
    (isClosed_eq (continuous_const.add (continuous_const.dist continuous_id))
      (continuous_const.dist continuous_id))
  obtain ⟨y, ⟨hy, he⟩, hm⟩ := hc.exists_isMaxOn ⟨x,hx,(ha x).mpr (wbtw_self_right _ _ _)⟩
    (continuous_const.dist continuous_id : Continuous (fun z => dist v z)).continuousOn
  refine ⟨y, hy, mem_segment_iff_wbtw.mpr ((ha y).mp he), ?_⟩
  intro z hz hs
  have h := mem_segment_iff_wbtw.mp hs
  have hl : dist v z ≤ dist v y := hm (show z ∈ P ∩ A from
    ⟨hz,(ha z).mpr (h.trans_left ((ha y).mp he))⟩)
  exact (dist_le_zero.mp (show dist y z ≤ 0 by linarith [dist_add_dist_eq_iff.mpr h])).symm

theorem avoiding (hp : IsPolyhedron P) (hv : v ∈ P) (hy : y ∈ P)
    (ht : ∀ z ∈ P, y ∈ segment ℝ v z → z = y) (hne : y ≠ v) :
    ∃ F, IsFacet P F ∧ v ∉ F ∧ y ∈ F := by
  have hc := hp.convex
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  obtain ⟨S, h⟩ := delete_redundant_rows (a := a) (b := b) (P := rowPolyhedron a b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx, hx⟩, fun hx => hx.2⟩)
  by_contra! hn
  obtain ⟨t, ht', hz⟩ := step h hy (AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hv)) (by
      intro i hi
      have he : ⟪a i, v⟫ = b i := by
        by_contra e
        exact hn _ (h.row_facet hc ⟨y,hy⟩ i) (fun hh => e hh.2) ⟨hy,hi⟩
      rw [vsub_eq_sub, inner_sub_right, he, sub_eq_zero]
      exact hi)
  have e := ht _ hz (openSegment_subset_segment _ _ _ (mem_openSegment_extension y v ht'))
  simp [vsub_eq_sub, ht'.ne', hne, sub_eq_zero] at e

theorem ray (hp : IsPolytope P) (hv : v ∈ P) (hx : x ∈ P) (ne : x ≠ v) :
    ∃! y, Last P v x y ∧ ∃ F, IsFacet P F ∧ v ∉ F ∧ y ∈ F := by
  obtain ⟨y, h⟩ := last_exists (v := v) hp hx
  exact ⟨y, ⟨h, avoiding hp.1 hv h.1 h.2.2
    ((mem_segment_iff_wbtw.mp h.2.1).left_ne_right_of_ne_left ne).symm⟩,
    fun _ k => last_unique ne k.1 h⟩

theorem extend_face (hp : IsPolyhedron P) (hv : v ∈ P) (hf : IsFace P F)
    (hn : F.Nonempty) (ho : v ∉ F) : ∃ G, IsFacet P G ∧ v ∉ G ∧ F ⊆ G := by
  obtain ⟨y, hy⟩ := relativeInterior_nonempty F hf.1 hn
  have hm := intrinsicInterior_subset hy
  have h := last_face hv hf ho hm (right_mem_segment ℝ v y)
  obtain ⟨G,hg,hvG,hyG⟩ := avoiding hp hv h.1 h.2.2 (by rintro rfl; contradiction)
  exact ⟨G,hg,hvG,hf.subset_of_intrinsicInterior_mem hg.1 hy hyG⟩

theorem first_exists (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C) :
    ∃ v, First r P v := by
  obtain ⟨h,hn⟩ := hc.2.1 _ hp
  have he : (P.extremePoints ℝ).Nonempty :=
    convexHull_nonempty_iff.mp ((polytope_eq_convexHull_vertices h hn) ▸ hn : (convexHull ℝ (P.extremePoints ℝ)).Nonempty)
  have hs : P.extremePoints ℝ ⊆ complexVertices C :=
    fun w hw => hc.2.2.1 P hp _ ⟨convex_singleton _,isExtreme_singleton.mpr hw⟩ (Set.singleton_nonempty _)
  suffices ∀ A : Set V, A.Finite → A ⊆ complexVertices C → A.Nonempty →
      ∃ v ∈ A, ∀ w ∈ A, r v w from this _ (finite_vertices h.1) hs he
  intro A ha
  induction A, ha using Set.Finite.induction_on with
  | empty => simp
  | @insert x A _ _ ih =>
    intro hi _
    obtain ⟨hx,hs⟩ := Set.insert_subset_iff.mp hi
    have hxx := (hr.1 x hx x hx).elim id id
    rcases A.eq_empty_or_nonempty with e|n
    · subst A
      exact ⟨x,by simp,by simpa using hxx⟩
    obtain ⟨y,hy,hm⟩ := ih hs n
    rcases hr.1 x hx y (hs hy) with hxy|hyx
    · refine ⟨x,Or.inl rfl, ?_⟩
      rintro w (rfl|hw)
      · exact hxx
      exact hr.2.2 _ hx _ (hs hy) _ (hs hw) hxy (hm _ hw)
    · refine ⟨y,Or.inr hy, ?_⟩
      rintro w (rfl|hw)
      · exact hyx
      exact hm _ hw

omit [FiniteDimensional ℝ V] in
theorem vertex (hc : IsPolytopeComplex C) (hp : P ∈ C) (hv : v ∈ P.extremePoints ℝ) :
    v ∈ complexVertices C :=
  hc.2.2.1 _ hp _ ⟨convex_singleton _, isExtreme_singleton.mpr hv⟩ (Set.singleton_nonempty _)

omit [FiniteDimensional ℝ V] in
theorem meet (hc : IsPolytopeComplex C) (hp : P ∈ C) (hf : F ∈ C) : IsFace P (P ∩ F) := by
  rcases hc.2.2.2 _ hp _ hf with e|h
  · rw [e]
    exact ⟨convex_empty, Set.empty_subset _, fun _ _ _ _ _ hz => False.elim hz⟩
  exact h.1

theorem extreme (hc : IsPolytopeComplex C) (hp : P ∈ C) (hv : v ∈ complexVertices C)
    (hm : v ∈ P) : v ∈ P.extremePoints ℝ := by
  have h := meet hc hp (show {v} ∈ C from hv)
  rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hm)] at h
  exact isExtreme_singleton.mp h.2

/-- Vertex sets built by adjoining first vertices along descending faces.
The empty set facilitates restriction and is excluded from the subdivision. -/
inductive Flag (C : Set (Set V)) (r : V → V → Prop) : Set V → Prop
  | nil : Flag C r ∅
  | cons {P F S : Set V} {v : V} : P ∈ C → First r P v → IsFace P F → v ∉ F →
      S ⊆ F → Flag C r S → Flag C r (insert v S)

omit [FiniteDimensional ℝ V] in
theorem Flag.down (h : Flag C r S) (ht : T ⊆ S) : Flag C r T := by
  induction h generalizing T with
  | nil => rw [Set.subset_empty_iff.mp ht]; exact .nil
  | @cons P F S v hp hv hf ho hs _ ih =>
    by_cases e : v ∈ T
    · have h' : T \ {v} ⊆ S := fun _ hx => (ht hx.1).resolve_left hx.2
      rw [show T = insert v (T \ {v}) by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem e]]
      exact .cons hp hv hf ho (h'.trans hs) (ih h')
    exact ih (fun x hx => (ht hx).resolve_left (by rintro rfl; contradiction))

theorem Flag.data (hc : IsPolytopeComplex C) (h : Flag C r S) :
    S.Finite ∧ S ⊆ complexVertices C ∧ (S.Nonempty → ∃ P ∈ C, S ⊆ P) := by
  induction h with
  | nil => simp
  | @cons P F S v hp hv hf _ hs _ ih =>
    exact ⟨ih.1.insert v, Set.insert_subset (vertex hc hp hv.1) ih.2.1,
      fun _ => ⟨P,hp,Set.insert_subset hv.1.1 (hs.trans hf.2.subset)⟩⟩

/-- The first vertex of a containing cell can be removed even when the flag
was originally constructed in a different cell of the complex. -/
theorem Flag.base (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C)
    (hv : First r P v) (h : Flag C r S) (hs : S ⊆ P) (hn : (S \ {v}).Nonempty) :
    ∃ F, IsFacet P F ∧ v ∉ F ∧ S \ {v} ⊆ F := by
  cases h with
  | nil => simp at hn
  | @cons Q F T w hq hw hf ho ht _ =>
    have hwP := hs (Set.mem_insert _ _)
    have hwC := vertex hc hq hw.1
    have hvC := vertex hc hp hv.1
    by_cases e : v ∈ Q
    · have eq := hr.2.1 v hvC w hwC (hv.2 w (extreme hc hp hwC hwP))
        (hw.2 v (extreme hc hq hvC e))
      subst w
      have sub : insert v T \ {v} ⊆ P ∩ F :=
        fun _ hx => ⟨hs hx.1,ht (hx.1.resolve_left hx.2)⟩
      have hF := hc.2.2.1 Q hq F hf ((hn.mono sub).mono Set.inter_subset_right)
      obtain ⟨G,hg,hvG,hl⟩ := extend_face (hc.2.1 _ hp).1.1 hv.1.1 (meet hc hp hF)
        (hn.mono sub) (fun hx => ho hx.2)
      exact ⟨G,hg,hvG,sub.trans hl⟩
    have sub : insert w T \ {v} ⊆ P ∩ Q :=
      fun _ hx => ⟨hs hx.1,Set.insert_subset hw.1.1 (ht.trans hf.2.subset) hx.1⟩
    obtain ⟨G,hg,hvG,hl⟩ := extend_face (hc.2.1 _ hp).1.1 hv.1.1 (meet hc hp hq)
      (hn.mono sub) (fun hx => e hx.2)
    exact ⟨G,hg,hvG,sub.trans hl⟩

theorem Flag.indep (hc : IsPolytopeComplex C) (h : Flag C r S) : AffineIndepOn ℝ id S := by
  induction h with
  | nil => exact affineIndepOn_empty _ _
  | @cons P F S v hp hv hf ho hs _ ih =>
    apply ih.id_insert
    intro hm
    rcases F.eq_empty_or_nonempty with e|hn
    · rw [Set.subset_empty_iff.mp (e ▸ hs : S ⊆ ∅)] at hm
      simp at hm
      exact AffineSubspace.notMem_bot _ _ _ hm
    obtain ⟨u, hu⟩ := face_exposed (hc.2.1 _ hp).1.1 hf hn
    obtain ⟨x,hx⟩ := hn
    rw [hu] at hx ho hs
    have hl : affineSpan ℝ S ≤ AffineSubspace.mk' x (LinearMap.ker
        (innerSL ℝ u).toLinearMap) := by
      apply affineSpan_le.mpr
      intro y hy
      apply AffineSubspace.mem_mk'.mpr
      change ⟪u, y - x⟫ = 0
      rw [inner_sub_right, sub_eq_zero]
      exact le_antisymm (hx.2 y (hs hy).1) ((hs hy).2 _ hx.1)
    have he : ⟪u,v - x⟫ = 0 := AffineSubspace.mem_mk'.mp (hl hm)
    rw [inner_sub_right, sub_eq_zero] at he
    exact ho ⟨hv.1.1, fun y hy => (hx.2 y hy).trans_eq he.symm⟩

theorem face_hull (hs : S.Finite) (hf : IsFace (convexHull ℝ S) F) :
    F = convexHull ℝ (S ∩ F) := by
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_right hf.1)
  rcases F.eq_empty_or_nonempty with e|hn
  · rw [e]; exact Set.empty_subset _
  have h := isPolytope_convexHull hs
  calc
    F = convexHull ℝ (F.extremePoints ℝ) := polytope_eq_convexHull_vertices
      ⟨face_polyhedral h.1 hf,h.2.subset hf.2.subset⟩ hn
    _ ⊆ convexHull ℝ (S ∩ F) := convexHull_mono fun _ hx =>
      ⟨extremePoints_convexHull_subset (hf.2.extremePoints_subset_extremePoints hx), hx.1⟩

theorem slice (hs : S.Finite) (hp : S ⊆ P) (hc : Convex ℝ P) (hf : IsFace P F) :
    convexHull ℝ S ∩ F = convexHull ℝ (S ∩ F) := by
  have h : IsFace (convexHull ℝ S) (convexHull ℝ S ∩ F) :=
    ⟨(convex_convexHull _ _).inter hf.1,Set.inter_subset_left,fun _ hx _ hy _ hz he =>
      ⟨hx,hf.2.left_mem_of_mem_openSegment (convexHull_min hp hc hx)
        (convexHull_min hp hc hy) hz.2 he⟩⟩
  simpa only [← Set.inter_assoc, Set.inter_eq_self_of_subset_left (subset_convexHull ℝ S)]
    using face_hull hs h

theorem simplex_face (hs : S.Finite) (hi : AffineIndepOn ℝ id S) (ht : T ⊆ S) :
    IsFace (convexHull ℝ S) (convexHull ℝ T) := by
  classical
  obtain ⟨U,hu,hi',he⟩ := exists_subset_affineIndependent_affineSpan_eq_top
    (show AffineIndependent ℝ (fun p : S => (p : V)) from hi)
  let b : AffineBasis U ℝ V := ⟨Subtype.val,hi',by simpa using he⟩
  have pos (i : U) : convexHull ℝ S ⊆ b.coord i ⁻¹' Set.Ici 0 := by
    apply convexHull_min _ ((convex_Ici _).affine_preimage _)
    intro x hx
    change 0 ≤ b.coord i (b ⟨x, hu hx⟩)
    rw [b.coord_apply]
    split <;> simp
  let H := {x ∈ convexHull ℝ S | ∀ i : U, (i : V) ∉ T → b.coord i x = 0}
  have hf : IsFace (convexHull ℝ S) H := by
    constructor
    · intro x hx y hy a c ha hc hac
      refine ⟨convex_convexHull ℝ S hx.1 hy.1 ha hc hac,fun i ho => ?_⟩
      have h := (convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage (b.coord i)
      exact h (show x ∈ b.coord i ⁻¹' {0} from hx.2 i ho)
        (show y ∈ b.coord i ⁻¹' {0} from hy.2 i ho) ha hc hac
    · refine ⟨fun _ hx => hx.1, ?_⟩
      intro x hx y hy z hz h
      rw [openSegment_eq_image_lineMap] at h
      obtain ⟨t,ht,rfl⟩ := h
      refine ⟨hx,fun i ho => ?_⟩
      have e := hz.2 i ho
      rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul] at e
      symm
      apply (show 0 ≤ b.coord i x from pos i hx).eq_or_lt.resolve_right
      intro hlt
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hlt)
        (mul_nonneg ht.1.le (show 0 ≤ b.coord i y from pos i hy)))) e
  have eq : S ∩ H = T := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      by_contra hn
      exact one_ne_zero ((b.coord_apply_eq ⟨x,hu hx⟩).symm.trans (h.2 _ hn))
    intro hx
    refine ⟨ht hx,subset_convexHull ℝ S (ht hx),fun i ho => ?_⟩
    exact b.coord_apply_ne (j := ⟨x,hu (ht hx)⟩) (by rintro rfl; exact ho hx)
  have h := face_hull hs hf
  rw [eq] at h
  rwa [← h]

theorem Flag.tip (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C)
    (hv : First r P v) (h : Flag C r S) (hs : S ⊆ P)
    (hx : x ∈ convexHull ℝ S) (ne : x ≠ v) :
    ∃ y, Last P v x y ∧ y ∈ convexHull ℝ (S \ {v}) ∧ (x ≠ y → v ∈ S) ∧
      ∃ F, IsFacet P F ∧ S \ {v} ⊆ F := by
  have hn : (S \ {v}).Nonempty := by
    by_contra! he
    have hl : S ⊆ {v} := Set.sdiff_eq_empty.mp he
    exact ne (convexHull_min hl (convex_singleton _) hx)
  obtain ⟨F,hf,ho,hl⟩ := h.base hc hr hp hv hs hn
  have hF := convexHull_min hl hf.1.1
  by_cases e : v ∈ S
  · rw [show S = insert v (S \ {v}) by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem e],
      convexHull_insert hn,convexJoin_singleton_left] at hx
    obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨y,last_face hv.1.1 hf.1 ho (hF hy) hy',hy,fun _ => e,F,hf,hl⟩
  have hx' : x ∈ convexHull ℝ (S \ {v}) :=
    convexHull_mono (show S ⊆ S \ {v} from fun _ hz => ⟨hz,by rintro rfl; contradiction⟩) hx
  exact ⟨x,last_face hv.1.1 hf.1 ho (hF hx') (right_mem_segment _ _ _),hx',
    fun n => (n rfl).elim,F,hf,hl⟩

/-- The two bases meet the ray at the same point. Restrict the second base
to the facet of the first and recurse in that facet. -/
theorem intersect_in {P S T : Set V} {x : V} (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C)
    (h : Flag C r S) (k : Flag C r T) (hs : S ⊆ P) (ht : T ⊆ P)
    (hx : x ∈ convexHull ℝ S) (hy : x ∈ convexHull ℝ T) : x ∈ convexHull ℝ (S ∩ T) := by
  obtain ⟨v,hv⟩ := first_exists hc hr hp
  have cp := (hc.2.1 _ hp).1.1.convex
  by_cases e : x = v
  · subst x
    exact subset_convexHull ℝ _ ⟨extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset (convexHull_min hs cp) ⟨hx,hv.1⟩),
      extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset (convexHull_min ht cp) ⟨hy,hv.1⟩)⟩
  obtain ⟨y,ly,sy,vy,F,hf,sf⟩ := h.tip hc hr hp hv hs hx e
  obtain ⟨z,lz,tz,vz,_⟩ := k.tip hc hr hp hv ht hy e
  obtain rfl := last_unique e ly lz
  have ty : y ∈ convexHull ℝ ((T \ {v}) ∩ F) := by
    rw [← slice ((k.data hc).1.sdiff) (Set.sdiff_subset.trans ht) cp hf.1]
    exact ⟨tz,convexHull_min sf hf.1.1 sy⟩
  have m := intersect_in hc hr (hc.2.2.1 _ hp _ hf.1 hf.2.1) (h.down Set.sdiff_subset)
    (k.down (Set.inter_subset_left.trans Set.sdiff_subset)) sf Set.inter_subset_right sy ty
  have my : y ∈ convexHull ℝ (S ∩ T) :=
    convexHull_mono (show (S \ {v}) ∩ ((T \ {v}) ∩ F) ⊆ S ∩ T from
      fun _ h => ⟨h.1.1,h.2.1.1⟩) m
  by_cases eq : x = y
  · exact eq.symm ▸ my
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ (S ∩ T) ⟨vy eq,vz eq⟩) my ly.2.1
termination_by affineDim P
decreasing_by have := hf.2.2.2; omega

theorem intersection (hc : IsPolytopeComplex C) (hr : Ordered C r)
    (h : Flag C r S) (k : Flag C r T) :
    convexHull ℝ S ∩ convexHull ℝ T = convexHull ℝ (S ∩ T) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  obtain ⟨P,hp,hs⟩ := (h.data hc).2.2 (convexHull_nonempty_iff.mp ⟨x,hx⟩)
  obtain ⟨Q,hq,ht⟩ := (k.data hc).2.2 (convexHull_nonempty_iff.mp ⟨x,hy⟩)
  have cp := (hc.2.1 _ hp).1.1.convex
  have cq := (hc.2.1 _ hq).1.1.convex
  have m : x ∈ convexHull ℝ (T ∩ (Q ∩ P)) := by
    rw [← slice (k.data hc).1 ht cq (meet hc hq hp)]
    exact ⟨hy,convexHull_min ht cq hy,convexHull_min hs cp hx⟩
  exact convexHull_mono (show S ∩ (T ∩ (Q ∩ P)) ⊆ S ∩ T from fun _ a => ⟨a.1,a.2.1⟩)
    (intersect_in hc hr hp h (k.down Set.inter_subset_left) hs
      (Set.inter_subset_right.trans Set.inter_subset_right) hx m)

omit [FiniteDimensional ℝ V] in
theorem point_flag (hp : P ∈ C) (hv : First r P v) : Flag C r {v} := by
  rw [show ({v} : Set V) = insert v ∅ by ext; simp]
  exact
    .cons hp hv (F := ∅) ⟨convex_empty, Set.empty_subset _, fun _ _ _ _ _ hz => False.elim hz⟩
      (by simp) (Set.empty_subset _) .nil

theorem cover {P : Set V} {x : V} (hc : IsPolytopeComplex C) (hr : Ordered C r)
    (hp : P ∈ C) (hx : x ∈ P) :
    ∃ S, Flag C r S ∧ S ⊆ P ∧ x ∈ convexHull ℝ S := by
  obtain ⟨v,hv⟩ := first_exists hc hr hp
  by_cases e : x = v
  · subst x
    exact ⟨_,point_flag hp hv,Set.singleton_subset_iff.mpr hv.1.1,
      subset_convexHull ℝ _ (Set.mem_singleton _)⟩
  obtain ⟨y,⟨hy,F,hf,ho,hm⟩,_⟩ := ray (hc.2.1 _ hp).1 hv.1.1 hx e
  obtain ⟨S,h,hs,hs'⟩ := cover hc hr (hc.2.2.1 P hp F hf.1 hf.2.1) hm
  refine ⟨_,.cons hp hv hf.1 ho hs h,Set.insert_subset hv.1.1 (hs.trans hf.1.2.subset),?_⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (convexHull_mono (Set.subset_insert _ _) hs') hy.2.1
termination_by affineDim P
decreasing_by have := hf.2.2.2; omega

theorem full {P S : Set V} (hc : IsPolytopeComplex C) (hr : Ordered C r)
    (hp : P ∈ C) (h : Flag C r S) (hs : S ⊆ P) :
    ∃ T, Flag C r T ∧ S ⊆ T ∧ T ⊆ P ∧ T.ncard = affineDim P + 1 := by
  obtain ⟨v,hv⟩ := first_exists hc hr hp
  by_cases e : P ⊆ {v}
  · have eq := Set.Subset.antisymm e (Set.singleton_subset_iff.mpr hv.1.1)
    refine ⟨_,point_flag hp hv,hs.trans e,Set.singleton_subset_iff.mpr hv.1.1,?_⟩
    rw [eq]
    simp [affineDim]
  have ex : ∃ F, IsFacet P F ∧ v ∉ F ∧ S \ {v} ⊆ F := by
    rcases (S \ {v}).eq_empty_or_nonempty with he|hn
    · obtain ⟨x,hx,ne⟩ := Set.not_subset.mp e
      obtain ⟨_,⟨_,F,hf,ho,_⟩,_⟩ := ray (hc.2.1 _ hp).1 hv.1.1 hx ne
      exact ⟨F,hf,ho,he ▸ Set.empty_subset _⟩
    exact h.base hc hr hp hv hs hn
  obtain ⟨F,hf,ho,hl⟩ := ex
  obtain ⟨T,k,st,tf,hd⟩ := full hc hr (hc.2.2.1 P hp F hf.1 hf.2.1) (h.down Set.sdiff_subset) hl
  refine ⟨_,.cons hp hv hf.1 ho tf k,?_,Set.insert_subset hv.1.1 (tf.trans hf.1.2.subset),?_⟩
  · intro x hx
    by_cases he : x = v
    · exact Or.inl he
    exact Or.inr (st ⟨hx,he⟩)
  rw [Set.ncard_insert_of_notMem (fun hx => ho (tf hx)) (k.data hc).1,hd,hf.2.2.2]
termination_by affineDim P
decreasing_by have := hf.2.2.2; omega

def subdivision (C : Set (Set V)) (r : V → V → Prop) : Set (Set V) :=
  {A | ∃ S, Flag C r S ∧ S.Nonempty ∧ A = convexHull ℝ S}

theorem underlying (hc : IsPolytopeComplex C) (h : S ∈ subdivision C r) :
    ∃ P ∈ C, S ⊆ P := by
  obtain ⟨T,k,hn,rfl⟩ := h
  obtain ⟨P,hp,ht⟩ := (k.data hc).2.2 hn
  exact ⟨P,hp,convexHull_min ht (hc.2.1 _ hp).1.1.convex⟩

theorem simple (hc : IsPolytopeComplex C) (h : S ∈ subdivision C r) : IsSimplex S := by
  obtain ⟨T,k,hn,e⟩ := h
  exact ⟨T,(k.data hc).1,hn,k.indep hc,e⟩

theorem complex (hc : IsPolytopeComplex C) (hr : Ordered C r) :
    IsPolytopeComplex (subdivision C r) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hv : (complexVertices C).Finite := hc.1.preimage
      (show Set.InjOn (fun x : V => ({x} : Set V)) (complexVertices C) from
        fun _ _ _ _ e => Set.singleton_injective e)
    apply (hv.powerset.image (convexHull ℝ)).subset
    rintro A ⟨S,h,_,rfl⟩
    exact ⟨S,(h.data hc).2.1,rfl⟩
  · rintro A ⟨S,h,hn,rfl⟩
    exact ⟨isPolytope_convexHull (h.data hc).1,convexHull_nonempty_iff.mpr hn⟩
  · rintro A ⟨S,h,_,rfl⟩ F hf hn
    have e := face_hull (h.data hc).1 hf
    exact ⟨_,h.down Set.inter_subset_left,convexHull_nonempty_iff.mp (e ▸ hn),e⟩
  · rintro A ⟨S,h,_,rfl⟩ B ⟨T,k,_,rfl⟩
    right
    rw [intersection hc hr h k]
    exact ⟨simplex_face (h.data hc).1 (h.indep hc) Set.inter_subset_left,
      simplex_face (k.data hc).1 (k.indep hc) Set.inter_subset_right⟩

theorem restricted (hc : IsPolytopeComplex C) (hr : Ordered C r)
    (hp : P ∈ C ∨ P = ∅) : IsTriangulation (cells (subdivision C r) P) P := by
  have hd := complex hc hr
  refine ⟨⟨hd.1.subset (fun _ h => h.1),fun _ h => hd.2.1 _ h.1,
    fun _ h _ hf hn => ⟨hd.2.2.1 _ h.1 _ hf hn,hf.2.subset.trans h.2⟩,
    fun _ h _ k => hd.2.2.2 _ h.1 _ k.1⟩,fun _ h => simple hc h.1,?_⟩
  ext x
  constructor
  · rintro ⟨S,h,hx⟩
    exact h.2 hx
  intro hx
  have hp' := hp.resolve_right (by rintro rfl; contradiction)
  obtain ⟨S,h,hs,hm⟩ := cover hc hr hp' hx
  exact ⟨_,⟨⟨_,h,convexHull_nonempty_iff.mp ⟨x,hm⟩,rfl⟩,
    convexHull_min hs (hc.2.1 _ hp').1.1.convex⟩,hm⟩

theorem pure (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C)
    (h : S ∈ cells (subdivision C r) P)
    (hm : ∀ T ∈ cells (subdivision C r) P, S ⊆ T → T ⊆ S) : affineDim S = affineDim P := by
  obtain ⟨⟨A,k,hn,rfl⟩,hs⟩ := h
  obtain ⟨T,g,ht,hl,he⟩ := full hc hr hp k ((subset_convexHull ℝ _).trans hs)
  have hT : convexHull ℝ T ∈ cells (subdivision C r) P :=
    ⟨⟨_,g,hn.mono ht,rfl⟩,convexHull_min hl (hc.2.1 _ hp).1.1.convex⟩
  rw [Set.Subset.antisymm (convexHull_mono ht) (hm _ hT (convexHull_mono ht)),
    affineDim,affineSpan_convexHull,direction_affineSpan,
    (g.indep hc).finrank_vectorSpan (g.data hc).1 (hn.mono ht),he,Nat.add_sub_cancel]

theorem point_cell (hp : P ∈ C) (hv : First r P v) : {v} ∈ subdivision C r :=
  ⟨_,point_flag hp hv,Set.singleton_nonempty _,(convexHull_singleton v).symm⟩

omit [FiniteDimensional ℝ V] in
theorem cone_eq : convexHull ℝ (insert v (convexHull ℝ S)) = convexHull ℝ (insert v S) := by
  rw [Set.insert_eq,Set.insert_eq,convexHull_convexHull_union_right]

theorem recursion (hc : IsPolytopeComplex C) (hr : Ordered C r) (hp : P ∈ C)
    (hv : First r P v) (S : Set V) :
    S ∈ cells (subdivision C r) P ↔ S = {v} ∨
      ∃ F, IsFacet P F ∧ v ∉ F ∧ ∃ T ∈ cells (subdivision C r) F,
        S = T ∨ S = convexHull ℝ (insert v T) := by
  constructor
  · rintro ⟨⟨T,h,hn,rfl⟩,hs⟩
    rcases (T \ {v}).eq_empty_or_nonempty with e|n
    · left
      have he := Set.sdiff_eq_empty.mp e
      obtain ⟨x,hx⟩ := hn
      have eq : x = v := he hx
      subst x
      rw [Set.Subset.antisymm he (Set.singleton_subset_iff.mpr hx),convexHull_singleton]
    obtain ⟨F,hf,ho,hl⟩ := h.base hc hr hp hv ((subset_convexHull ℝ _).trans hs) n
    right
    refine ⟨F,hf,ho,_,⟨⟨_,h.down Set.sdiff_subset,n,rfl⟩,convexHull_min hl hf.1.1⟩,?_⟩
    by_cases he : v ∈ T
    · right
      rw [cone_eq,Set.insert_sdiff_singleton,Set.insert_eq_of_mem he]
    left
    rw [show T \ {v} = T from Set.Subset.antisymm Set.sdiff_subset
      (fun _ hx => ⟨hx,by rintro rfl; contradiction⟩)]
  rintro (rfl|⟨F,hf,ho,T,ht,rfl|rfl⟩)
  · exact ⟨point_cell hp hv,Set.singleton_subset_iff.mpr hv.1.1⟩
  · exact ⟨ht.1,ht.2.trans hf.1.2.subset⟩
  obtain ⟨⟨A,h,hn,rfl⟩,hs⟩ := ht
  refine ⟨⟨_,.cons hp hv hf.1 ho ((subset_convexHull ℝ _).trans hs) h,
    Set.insert_nonempty _ _,cone_eq⟩,?_⟩
  exact convexHull_min (Set.insert_subset hv.1.1 (hs.trans hf.1.2.subset))
    (hc.2.1 _ hp).1.1.convex

theorem triangulate :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set (Set V)} (r : V → V → Prop), IsPolytopeComplex C → Ordered C r →
    ∃ D : Set (Set V), IsTriangulation D (complexSupport C) ∧
      complexVertices D = complexVertices C ∧
      (∀ S ∈ D, ∃ P ∈ C, S ⊆ P) ∧
      ∀ P ∈ C, IsTriangulation (cells D P) P ∧
        (∀ F, IsFace P F → IsTriangulation (cells D F) F) ∧
        (∀ S ∈ cells D P, (∀ T ∈ cells D P, S ⊆ T → T ⊆ S) → affineDim S = affineDim P) ∧
        ∃ v, First r P v ∧
          (∀ x ∈ P, x ≠ v → ∃! y, Last P v x y ∧ ∃ F, IsFacet P F ∧ v ∉ F ∧ y ∈ F) ∧
          ∀ S, S ∈ cells D P ↔ S = {v} ∨
            ∃ F, IsFacet P F ∧ v ∉ F ∧ ∃ T ∈ cells D F, S = T ∨ S = convexHull ℝ (insert v T) := by
  intro V _ _ _ C r hc hr
  refine ⟨subdivision C r,⟨complex hc hr,fun _ h => simple hc h,?_⟩,?_,
    fun _ h => underlying hc h,?_⟩
  · ext x
    constructor
    · rintro ⟨S,h,hx⟩
      obtain ⟨P,hp,hs⟩ := underlying hc h
      exact ⟨P,hp,hs hx⟩
    rintro ⟨P,hp,hx⟩
    obtain ⟨S,h,_,hm⟩ := cover hc hr hp hx
    exact ⟨_,⟨_,h,convexHull_nonempty_iff.mp ⟨x,hm⟩,rfl⟩,hm⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨S,h,⟨y,hy⟩,he⟩ := (show {x} ∈ subdivision C r from hx)
      have hm : y ∈ ({x} : Set V) := he.symm ▸ subset_convexHull ℝ S hy
      exact (show y = x from hm) ▸ (h.data hc).2.1 hy
    intro hx
    obtain ⟨v,hv⟩ := first_exists hc hr (show {x} ∈ C from hx)
    have e : v = x := hv.1.1
    subst v
    exact point_cell hx hv
  intro P hp
  obtain ⟨v,hv⟩ := first_exists hc hr hp
  refine ⟨restricted hc hr (.inl hp),?_,fun _ h => pure hc hr hp h,
    v,hv,fun _ hx ne => ray (hc.2.1 _ hp).1 hv.1.1 hx ne,recursion hc hr hp hv⟩
  intro F hf
  apply restricted hc hr
  exact F.eq_empty_or_nonempty.elim Or.inr (fun hn => Or.inl (hc.2.2.1 _ hp _ hf hn))

end A056.Geometry.Pulling
