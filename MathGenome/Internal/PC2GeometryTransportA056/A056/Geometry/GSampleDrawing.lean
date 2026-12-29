import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSampleDrawing
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Ring

noncomputable section
universe u
open Specs.FiniteCombinatorics.Graph.Plane.Foundations
open scoped Classical
namespace A056.PlaneDrawing
variable {V : Type u} [Finite V] {G : SimpleGraph V}

private lemma onLine {a b x : Point} (hx : x ∈ segment ℝ a b) :
    x ∈ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma finiteMeet {a b c d : Point} (h : line[ℝ, a, b] ≠ line[ℝ, c, d]) :
    {x : Point | x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d]}.Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra ne
  exact h ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 ne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 ne))

private lemma supportLine {n : ℕ} {u v : Fin n → Point} {a b : Point}
    (ne : a ≠ b) (h : segment ℝ a b ⊆ ⋃ i, segment ℝ (u i) (v i)) :
    ∃ i, line[ℝ, a, b] = line[ℝ, u i, v i] := by
  by_contra! hn
  have hi : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ ne).injOn
      (Set.Icc_infinite zero_lt_one)
  apply hi
  refine (Set.finite_iUnion (fun i => finiteMeet (hn i))).subset ?_
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  exact Set.mem_iUnion.mpr ⟨i, onLine hx, onLine hi⟩

private lemma transverseLines {a b c d : Point}
    (h : (b.1-a.1)*(d.2-c.2) ≠ (b.2-a.2)*(d.1-c.1)) :
    line[ℝ, a, b] ≠ line[ℝ, c, d] := by
  intro he
  obtain ⟨z,hz⟩ := AffineSubspace.direction_affineSpan_pair_le_iff_exists_smul.mp
    (congrArg AffineSubspace.direction he).le
  change z • (d - c) = b - a at hz
  apply h
  change (b-a).1 * (d-c).2 = (b-a).2 * (d-c).1
  rw [← hz]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma polygonalEdge (D : PlaneDrawing G) (e : G.edgeSet) : IsPolygonal (D.edge e) := by
  obtain ⟨e,h⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b => exact (D.edge_arc a b h).1

private lemma finiteTransverse (D : PlaneDrawing G) (e f : G.edgeSet) :
    {x | D.TransverseAt e f x}.Finite := by
  obtain ⟨n,u,v,he⟩ := polygonalEdge D e
  obtain ⟨m,w,z,hf⟩ := polygonalEdge D f
  let X := fun i j => {x : Point | x ∈ line[ℝ, u i, v i] ∧ x ∈ line[ℝ, w j, z j] ∧
    line[ℝ, u i, v i] ≠ line[ℝ, w j, z j]}
  have fin (i j) : (X i j).Finite := by
    by_cases h : line[ℝ, u i, v i] = line[ℝ, w j, z j]
    · simp [X,h]
    · exact (finiteMeet h).subset fun _ hx => ⟨hx.1,hx.2.1⟩
  refine (Set.finite_iUnion fun i => Set.finite_iUnion (fin i)).subset ?_
  rintro x ⟨a,b,c,d,hab,hcd,hx,hy,h⟩
  rw [he] at hab
  rw [hf] at hcd
  obtain ⟨i,hi⟩ := supportLine (by rintro rfl; simp at h) hab
  obtain ⟨j,hj⟩ := supportLine (by rintro rfl; simp at h) hcd
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,?_⟩⟩
  unfold X
  simp only [Set.mem_ofPred_eq, ← hi, ← hj]
  exact ⟨onLine (openSegment_subset_segment _ _ _ hx),
    onLine (openSegment_subset_segment _ _ _ hy),transverseLines h⟩

theorem crossings_finite (D : PlaneDrawing G) (h : D.Good) : D.crossings.Finite := by
  refine (Set.finite_iUnion fun e => Set.finite_iUnion (finiteTransverse D e)).subset ?_
  rintro x ⟨e,f,ne,hx⟩
  exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨f,(h.2 e f ne x hx).2.1⟩⟩

omit [Finite V] in
private lemma lift_mem {S : Set V} {e : (G.induce S).edgeSet} {v : V} :
    v ∈ (liftEdge G S e).val ↔ ∃ w : S, w ∈ e.val ∧ w.val = v :=
  Sym2.mem_map (f := Subtype.val)

theorem edge_survival {V : Type u} [Finite V] {G : SimpleGraph V} (S : Set V) (e : G.edgeSet) :
    e ∈ Set.range (liftEdge G S) ↔ ↑e.val.toFinset ⊆ S := by
  constructor
  · rintro ⟨f,rfl⟩ v hv
    obtain ⟨w,_,rfl⟩ := lift_mem.mp (Sym2.mem_toFinset.mp hv)
    exact w.property
  · obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      have ha : a ∈ S := h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
      have hb : b ∈ S := h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
      exact ⟨⟨s((⟨a,ha⟩ : S), (⟨b,hb⟩ : S)), he⟩,rfl⟩

theorem interior_restrict (D : PlaneDrawing G) (S : Set V) (e : (G.induce S).edgeSet) :
    (D.restrict S).edgeInterior e = D.edgeInterior (liftEdge G S e) := by
  unfold edgeInterior
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.val,lift_mem.mpr ⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := lift_mem.mp hv
    exact ⟨w,hw,rfl⟩

theorem good_restrict (D : PlaneDrawing G) (h : D.Good) (S : Set V) :
    (D.restrict S).Good := by
  constructor
  · intro e v
    rw [interior_restrict]
    exact h.1 _ v
  intro e f ne x hx
  rw [interior_restrict, interior_restrict] at hx
  obtain ⟨hd,ht,hu⟩ := h.2 _ _ ((liftEdge G S).injective.ne ne) x hx
  refine ⟨fun v he hf => hd v (lift_mem.mpr ⟨v,he,rfl⟩) (lift_mem.mpr ⟨v,hf,rfl⟩),ht,?_⟩
  intro g hg
  rw [interior_restrict] at hg
  exact (hu _ hg).imp (fun he => (liftEdge G S).injective he) (fun hf => (liftEdge G S).injective hf)

theorem crossings_subset (D : PlaneDrawing G) (S : Set V) :
    (D.restrict S).crossings ⊆ D.crossings := by
  rintro x ⟨e,f,ne,hx⟩
  rw [interior_restrict,interior_restrict] at hx
  exact ⟨_,_,(liftEdge G S).injective.ne ne,hx⟩

omit [Finite V] in
private lemma edge_card (e : G.edgeSet) : e.val.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)

theorem crossing_survival (D : PlaneDrawing G) (h : D.Good) (e f : G.edgeSet)
    (ne : e ≠ f) (x : Point) (hx : x ∈ D.edgeInterior e ∩ D.edgeInterior f) :
    (e.val.toFinset ∪ f.val.toFinset).card = 4 ∧
    ∀ S : Set V, x ∈ (D.restrict S).crossings ↔ ↑(e.val.toFinset ∪ f.val.toFinset : Finset V) ⊆ S := by
  obtain ⟨hd,_,hu⟩ := h.2 e f ne x hx
  constructor
  · have dis : Disjoint e.val.toFinset f.val.toFinset :=
      Finset.disjoint_left.mpr fun v he hf =>
        hd v (Sym2.mem_toFinset.mp he) (Sym2.mem_toFinset.mp hf)
    rw [Finset.card_union_of_disjoint dis,edge_card,edge_card]
  intro S
  rw [Finset.coe_union,Set.union_subset_iff,← edge_survival,← edge_survival]
  constructor
  · rintro ⟨a,b,hab,hy⟩
    rw [interior_restrict,interior_restrict] at hy
    have hn := (liftEdge G S).injective.ne hab
    rcases hu _ hy.1 with ha|ha <;> rcases hu _ hy.2 with hb|hb
    · exact (hn (ha.trans hb.symm)).elim
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    · exact (hn (ha.trans hb.symm)).elim
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    refine ⟨a,b,fun he => ne (congrArg _ he),?_⟩
    rwa [interior_restrict,interior_restrict]

section Sampling
variable {W : Type u} [Fintype W]

theorem retention_probability (p : ℝ) (T : Finset W) :
    (∑ r : W → Bool, if ↑T ⊆ retained r then weight p r else 0) = p ^ T.card := by
  let f (v : W) (b : Bool) : ℝ :=
    if v ∈ T → b = true then (if b then p else 1-p) else 0
  calc
    _ = ∑ r : W → Bool, ∏ v, f v (r v) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold f
      rw [Finset.prod_ite_zero]
      have eq : (↑T ⊆ retained r) ↔ ∀ v ∈ (Finset.univ : Finset W), v ∈ T → r v = true :=
        ⟨fun h v _ hv => h hv,fun h v hv => h v (Finset.mem_univ v) hv⟩
      simp only [eq,weight]
      split <;> simp_all only
    _ = ∏ v, ∑ b, f v b := (Fintype.prod_sum f).symm
    _ = ∏ v : W, if v ∈ T then p else 1 := by
      apply Finset.prod_congr rfl
      intro v _
      rw [Fintype.sum_bool]
      by_cases hv : v ∈ T <;> simp [f,hv]
    _ = _ := by rw [← Finset.prod_filter]; simp

private lemma count_range {I J : Type*} [Fintype I] (g : J → I)
    (hg : Function.Injective g) (P : I → Prop) [DecidablePred P]
    (h : ∀ i, i ∈ Set.range g ↔ P i) :
    (Nat.card J : ℝ) = ∑ i, if P i then (1 : ℝ) else 0 := by
  have he : Set.range g = {i | P i} := Set.ext h
  rw [← Set.ncard_range_of_injective hg, he, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  congr 2

private lemma expected {I : Type*} [Fintype I] (p : ℝ) (k : ℕ)
    (labels : I → Finset W) (hk : ∀ i, (labels i).card = k)
    (N : (W → Bool) → ℕ)
    (h : ∀ r, (N r : ℝ) = ∑ i, if ↑(labels i) ⊆ retained r then (1 : ℝ) else 0) :
    (∑ r, weight p r * (N r : ℝ)) = p ^ k * Nat.card I := by
  simp_rw [h, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [retention_probability, hk]
  simp [Nat.card_eq_fintype_card,mul_comm]

theorem sampling {H : SimpleGraph W} (D : PlaneDrawing H) (h : D.Good)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
  (∀ r : W → Bool, 0 ≤ weight p r) ∧
  (∑ r : W → Bool, weight p r) = 1 ∧
  (∀ T : Finset W, (∑ r : W → Bool, if ↑T ⊆ retained r then weight p r else 0) = p ^ T.card) ∧
  (∑ r : W → Bool, weight p r * (Nat.card ↥(retained r) : ℝ)) = p * Nat.card W ∧
  (∑ r : W → Bool, weight p r * (Nat.card (H.induce (retained r)).edgeSet : ℝ)) =
    p^2 * Nat.card H.edgeSet ∧
  (∑ r : W → Bool, weight p r * ((D.restrict (retained r)).crossingCount : ℝ)) =
    p^4 * D.crossingCount := by
  refine ⟨?_,?_,retention_probability p,?_,?_,?_⟩
  · intro r
    exact Finset.prod_nonneg fun v _ => ite_nonneg hp (sub_nonneg.mpr hp')
  · simpa using retention_probability p (∅ : Finset W)
  · conv_rhs => lhs; rw [← pow_one p]
    apply expected p 1 (fun v : W => {v}) (fun _ => Finset.card_singleton _)
    intro r
    apply count_range (Subtype.val : retained r → W) Subtype.val_injective
    intro i
    simp
  · let _ := Fintype.ofFinite H.edgeSet
    apply expected p 2 (fun e : H.edgeSet => e.val.toFinset) edge_card
    intro r
    exact count_range (liftEdge H (retained r)) (liftEdge H (retained r)).injective _
      (edge_survival _)
  · let _ := (crossings_finite D h).fintype
    have lab (x : D.crossings) : ∃ T : Finset W, T.card = 4 ∧
        ∀ S : Set W, x.val ∈ (D.restrict S).crossings ↔ ↑T ⊆ S := by
      obtain ⟨e,f,ne,hx⟩ := x.property
      exact ⟨_,crossing_survival D h e f ne x.val hx⟩
    choose labels hk hs using lab
    unfold crossingCount
    rw [← Nat.card_coe_set_eq D.crossings]
    apply expected p 4 labels hk
    intro r
    rw [← Nat.card_coe_set_eq]
    apply count_range (Set.inclusion (crossings_subset D (retained r))) (Set.inclusion_injective _)
    intro i
    rw [Set.range_inclusion]
    exact hs i _
end Sampling
end A056.PlaneDrawing
