import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPlanarBound
import MathGenome.Internal.FiniteCombinatorics.FiniteCombinatorics.Graph.Plane.EdgeBounds
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

noncomputable section
universe u
namespace A056.GPlanarBound
open Specs.FiniteCombinatorics.Graph.Plane.Foundations
open Set
variable {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G)

private theorem arc (e : G.edgeSet) :
    ∃ a b, IsSimplePolygonalArc (D.point a) (D.point b) (D.edge e) ∧ e.val = s(a,b) := by
  obtain ⟨⟨a,b⟩,h⟩ := e
  exact ⟨a,b,D.edge_arc a b h,rfl⟩

private theorem incidence (h : D.Good) (e : G.edgeSet) (v : V) :
    D.point v ∈ D.edge e ↔ v ∈ e.val := by
  constructor
  · intro hv
    by_contra hn
    apply h.1 e v
    refine ⟨hv, ?_⟩
    rintro ⟨w,hw,he⟩
    exact hn (D.point_injective he ▸ (show w ∈ e.val from hw))
  · obtain ⟨a,b,⟨_,p,_,hp⟩,he⟩ := arc D e
    rw [he, ← hp, Sym2.mem_iff]
    rintro (rfl|rfl)
    · exact ⟨0,p.source⟩
    · exact ⟨1,p.target⟩

theorem drawing (h : D.Good) (hc : D.crossings = ∅) :
    ∃ P : Drawing G, P.point = D.point ∧ P.edge = D.edge := by
  refine ⟨⟨D.point,D.point_injective,D.edge,D.edge_arc,incidence D h,?_⟩,rfl,rfl⟩
  intro e f hef
  ext x
  constructor
  · rintro ⟨he,hf⟩
    by_cases hx : x ∈ range D.point
    · obtain ⟨v,rfl⟩ := hx
      exact ⟨v,⟨(incidence D h e v).mp he,(incidence D h f v).mp hf⟩,rfl⟩
    have : x ∈ D.crossings :=
      ⟨e,f,hef,⟨he,fun hi => hx (image_subset_range _ _ hi)⟩,
        hf,fun hi => hx (image_subset_range _ _ hi)⟩
    rw [hc] at this
    contradiction
  · rintro ⟨v,⟨he,hf⟩,rfl⟩
    exact ⟨(incidence D h e v).mpr he,(incidence D h f v).mpr hf⟩

private theorem relaxed (h : Planar G) : Nat.card G.edgeSet ≤ 3 * Nat.card V := by
  classical
  by_cases hv : 3 ≤ Nat.card V
  · exact (FiniteCombinatorics.Graph.Plane.EdgeBounds.planar_edge_bound h hv).trans
      (Nat.sub_le _ _)
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hv
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  apply G.card_edgeFinset_le_card_choose_two.trans
  have : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases this with h0|h1|h2 <;> simp [*]

theorem planarBound (h : D.Good) (hc : D.crossings = ∅) :
    Nat.card G.edgeSet ≤ 3 * Nat.card V :=
  relaxed ⟨(drawing D h hc).choose⟩

private theorem onLine {x a b : Point} (h : x ∈ segment ℝ a b) : x ∈ line[ℝ,a,b] := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t,_,rfl⟩ := h
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,rfl⟩

private theorem supports (e : G.edgeSet) :
    ∃ S : Set (Point × Point), S.Finite ∧ ∀ a b : Point, a ≠ b →
      segment ℝ a b ⊆ D.edge e → ∃ p ∈ S, line[ℝ,a,b] = line[ℝ,p.1,p.2] := by
  obtain ⟨_,_,⟨⟨n,c,d,he⟩,_⟩,_⟩ := arc D e
  refine ⟨range (fun i => (c i,d i)), finite_range _, ?_⟩
  intro a b hab hs
  by_contra hn
  have hi : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hab).injOn
  apply hi
  rw [he] at hs
  rw [← inter_eq_self_of_subset_left hs, inter_iUnion]
  apply finite_iUnion
  intro i
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hxy
  exact hn ⟨(c i,d i),⟨i,rfl⟩,
    (affineSpan_pair_eq_of_mem_of_mem_of_ne (onLine hx.1) (onLine hy.1) hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (onLine hx.2) (onLine hy.2) hxy)⟩

private theorem different {a b c d : Point}
    (ht : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)) :
    line[ℝ,a,b] ≠ line[ℝ,c,d] := by
  intro he
  have hc : c ∈ line[ℝ,a,b] := he.symm ▸ left_mem_affineSpan_pair ℝ c d
  have hd : d ∈ line[ℝ,a,b] := he.symm ▸ right_mem_affineSpan_pair ℝ c d
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hd
  apply ht
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem finiteCrossings (h : D.Good) : D.crossings.Finite := by
  classical
  choose S hS hs using supports D
  let T := ⋃ e, S e
  have hT : T.Finite := finite_iUnion hS
  let L := fun p : Point × Point => line[ℝ,p.1,p.2]
  have hf : (⋃ p ∈ T, ⋃ q ∈ T, {x : Point | x ∈ L p ∧ x ∈ L q ∧ L p ≠ L q}).Finite := by
    refine hT.biUnion fun p _ => hT.biUnion fun q _ => Set.Subsingleton.finite ?_
    intro x hx y hy
    by_contra hxy
    exact hx.2.2 ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2.1 hy.2.1 hxy))
  apply hf.subset
  rintro x ⟨e,f,hef,hx⟩
  obtain ⟨a,b,c,d,ha,hc,hab,hcd,ht⟩ := (h.2 e f hef x hx).2.1
  obtain ⟨p,hp,ep⟩ := hs e a b (by rintro rfl; simp at ht) ha
  obtain ⟨q,hq,eq⟩ := hs f c d (by rintro rfl; simp at ht) hc
  refine mem_biUnion (mem_iUnion.mpr ⟨e,hp⟩ : p ∈ T) (mem_biUnion
    (mem_iUnion.mpr ⟨f,hq⟩ : q ∈ T) ?_)
  change x ∈ line[ℝ,p.1,p.2] ∧ x ∈ line[ℝ,q.1,q.2] ∧ line[ℝ,p.1,p.2] ≠ line[ℝ,q.1,q.2]
  rw [← ep, ← eq]
  exact ⟨onLine (openSegment_subset_segment _ _ _ hab),
    onLine (openSegment_subset_segment _ _ _ hcd), different ht⟩

theorem crossingBound (h : D.Good) :
    Nat.card G.edgeSet - 3 * Nat.card V ≤ D.crossingCount := by
  classical
  have pair : ∀ x : D.crossings, ∃ e f : G.edgeSet, e ≠ f ∧
      x.val ∈ D.edgeInterior e ∩ D.edgeInterior f := fun x => x.property
  choose cut other hne hmem using pair
  let R := range fun x => (cut x).val
  have hR : R ⊆ G.edgeSet := by
    rintro _ ⟨x,rfl⟩
    exact (cut x).property
  have size : R.ncard ≤ D.crossingCount := by
    let : Finite D.crossings := (finiteCrossings D h).to_subtype
    unfold R PlaneDrawing.crossingCount
    rw [← image_univ, ← Nat.card_coe_set_eq D.crossings, ← ncard_univ]
    exact ncard_image_le (finite_univ : (univ : Set D.crossings).Finite)
  let H := G.deleteEdges R
  have sub : H ≤ G := SimpleGraph.deleteEdges_le R
  have keep (e : H.edgeSet) : e.val ∈ G.edgeSet ∧ e.val ∉ R := by
    exact Set.ext_iff.mp (G.edgeSet_deleteEdges R) e.val |>.mp e.property
  let i : H.edgeSet → G.edgeSet := fun e => ⟨e.val,(keep e).1⟩
  have inj : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun a : G.edgeSet => a.val) he)
  let P : PlaneDrawing H :=
    ⟨D.point,D.point_injective,fun e => D.edge (i e),fun a b hab => D.edge_arc a b (sub hab)⟩
  have free : P.crossings = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨e,f,hef,hx⟩
    have hx' : x ∈ D.edgeInterior (i e) ∩ D.edgeInterior (i f) := hx
    let y : D.crossings := ⟨x,i e,i f,inj.ne hef,hx'⟩
    have hy : x ∈ D.edgeInterior (cut y) := (hmem y).1
    have hr : (cut y).val ∈ R := ⟨y,rfl⟩
    rcases (h.2 (i e) (i f) (inj.ne hef) x hx').2.2 (cut y) hy with he|hf
    · rw [he] at hr
      exact (keep e).2 hr
    · rw [hf] at hr
      exact (keep f).2 hr
  have good : P.Good := by
    refine ⟨fun e v => h.1 (i e) v, ?_⟩
    intro e f hef x hx
    have bad : x ∈ P.crossings := ⟨e,f,hef,hx⟩
    rw [free] at bad
    contradiction
  have bound := planarBound P good free
  rw [Nat.card_coe_set_eq, show H = G.deleteEdges R from rfl,
    SimpleGraph.edgeSet_deleteEdges] at bound
  rw [Nat.card_coe_set_eq, ← ncard_sdiff_add_ncard_of_subset hR]
  omega

end A056.GPlanarBound
