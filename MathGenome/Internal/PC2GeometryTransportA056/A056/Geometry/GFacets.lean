import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_04

open Filter Topology
open scoped RealInnerProductSpace
open VariationalNotes.ConvexGeometry (mem_relativeInterior_iff_extendible)
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {P F G : Set V}

omit [FiniteDimensional ℝ V] in
abbrev GFacets.presentation (P : Set V) (a : ι → V) (b : ι → ℝ) :=
  IsIrredundantPresentation P a b

theorem face_trans (h : IsFace P F) (k : IsFace F G) : IsFace P G :=
  ⟨k.1, h.2.trans k.2⟩

theorem face_nested (h : IsFace P F) (k : IsFace P G) (s : G ⊆ F) : IsFace F G :=
  ⟨k.1, k.2.mono h.2.subset s⟩

theorem face_polyhedral (hP : IsPolyhedron P) (h : IsFace P F) : IsPolyhedron F := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · refine ⟨Unit, inferInstance, fun _ => 0, fun _ => -1, ?_⟩
    ext x
    simp [rowPolyhedron]
  obtain ⟨u, hu⟩ := face_exposed hP h hn
  obtain ⟨z, hz⟩ := hn
  rw [hu] at hz ⊢
  obtain ⟨ι, _, a, b, rfl⟩ := hP
  refine ⟨Option ι, inferInstance, (fun i => Option.elim i (-u) a), (fun i => Option.elim i (-⟪u, z⟫) b), ?_⟩
  ext x
  constructor
  · intro hx i
    cases i with
    | some i => exact hx.1 i
    | none =>
      change ⟪-u, x⟫ ≤ -⟪u, z⟫
      rw [inner_neg_left, neg_le_neg_iff]
      exact hx.2 z hz.1
  · intro hx
    have he : ⟪-u, x⟫ ≤ -⟪u, z⟫ := hx none
    rw [inner_neg_left, neg_le_neg_iff] at he
    exact ⟨fun i => hx (some i), fun y hy => (hz.2 y hy).trans he⟩

theorem delete_redundant_rows
    (h : ∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ x ∈ rowPolyhedron a b) :
    ∃ S : Set ι, IsIrredundantPresentation P (fun i : S => a i) (fun i : S => b i) := by
  classical
  let D : Set (Set ι) := {S | ∀ x ∈ affineSpan ℝ P, (∀ i ∈ S, ⟪a i, x⟫ ≤ b i) → x ∈ P}
  have hu : Set.univ ∈ D := fun x hx k => (h x).mpr ⟨hx, fun i => k i trivial⟩
  obtain ⟨S, hs, hm⟩ := (Set.toFinite D).exists_minimal ⟨_, hu⟩
  refine ⟨S, fun x => ⟨fun hx => ⟨((h x).mp hx).1, fun i => ((h x).mp hx).2 i⟩,
    fun hx => hs x hx.1 (fun i hi => hx.2 ⟨i, hi⟩)⟩, ?_⟩
  intro i
  have hn : S \ {i.val} ∉ D := fun hd =>
    (hm hd Set.sdiff_subset i.property).2 rfl
  change ¬ ∀ x ∈ affineSpan ℝ P, (∀ j ∈ S \ {i.val}, ⟪a j, x⟫ ≤ b j) → x ∈ P at hn
  push Not at hn
  obtain ⟨x, hx, k, n⟩ := hn
  refine ⟨x, hx, lt_of_not_ge (fun hi => n (hs x hx ?_)), fun j hj =>
    k j ⟨j.property, fun e => hj (Subtype.ext e)⟩⟩
  intro j hj
  by_cases e : j = i.val
  · subst j
    exact hi
  exact k j ⟨hj, e⟩

theorem IsFace.dim_lt (h : IsFace P F) (hc : Convex ℝ P) (hn : F.Nonempty)
    (hne : F ≠ P) : affineDim F < affineDim P := by
  have hs := affineSpan_mono ℝ h.2.subset
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne (AffineSubspace.direction_le hs)
  intro hd
  obtain ⟨x, hx⟩ := relativeInterior_nonempty F h.1 hn
  have he := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd
    (hn.mono (subset_affineSpan ℝ F)) hs
  have hp : x ∈ intrinsicInterior ℝ P := by
    rw [mem_intrinsicInterior, ← he]
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
    exact ⟨y, interior_mono (Set.preimage_mono h.2.subset) hy, rfl⟩
  have hh : IsFace P P := ⟨hc, IsExtreme.rfl⟩
  exact hne (Set.Subset.antisymm h.2.subset
    (hh.subset_of_intrinsicInterior_mem h hp (intrinsicInterior_subset hx)))

theorem affine_no_facet (S : AffineSubspace ℝ V) (F : Set V) : ¬ IsFacet (S : Set V) F := by
  rintro ⟨h, ⟨x, hx⟩, hn, _⟩
  have hS : IsFace (S : Set V) S := ⟨S.convex, IsExtreme.rfl⟩
  apply hn
  refine Set.Subset.antisymm h.2.subset (hS.subset_of_intrinsicInterior_mem h ?_ hx)
  apply (mem_relativeInterior_iff_extendible _ S.convex x (h.2.subset hx)).mpr
  intro y hy
  refine ⟨1, one_pos, ?_⟩
  rw [add_comm]
  exact S.smul_vsub_vadd_mem _ (h.2.subset hx) hy (h.2.subset hx)

namespace IsIrredundantPresentation

variable (h : IsIrredundantPresentation P a b)
include h

theorem strict {p : V} (hc : Convex ℝ P) (hp : p ∈ intrinsicInterior ℝ P) (i : ι) :
    ⟪a i, p⟫ < b i := by
  have hp' := intrinsicInterior_subset hp
  apply lt_of_le_of_ne (((h.1 p).mp hp').2 i)
  intro e
  obtain ⟨y, hy, hv, _⟩ := h.2 i
  have hl : affineSpan ℝ P ≤ AffineSubspace.mk' p (LinearMap.ker
      (innerSL ℝ (a i)).toLinearMap) := by
    apply affineSpan_le.mpr
    intro z hz
    obtain ⟨s, hs, hw⟩ := (mem_relativeInterior_iff_extendible P hc p hp').mp hp z hz
    have hk := ((h.1 _).mp hw).2 i
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, e] at hk
    apply AffineSubspace.mem_mk'.mpr
    change ⟪a i, z - p⟫ = 0
    rw [inner_sub_right, e, sub_eq_zero]
    exact le_antisymm (((h.1 _).mp hz).2 i)
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith : s * (b i - ⟪a i, z⟫) ≤ 0) hs))
  have hz : ⟪a i, y - p⟫ = 0 := AffineSubspace.mem_mk'.mp (hl hy)
  rw [inner_sub_right, e] at hz
  exact hv.ne (sub_eq_zero.mp hz).symm

theorem crossing (hc : Convex ℝ P) (hn : P.Nonempty) (i : ι) :
    ∃ x ∈ P, ⟪a i, x⟫ = b i ∧ ∀ j, j ≠ i → ⟪a j, x⟫ < b j := by
  obtain ⟨p, hp⟩ := relativeInterior_nonempty P hc hn
  obtain ⟨y, hy, hv, ho⟩ := h.2 i
  have hl := h.strict hc hp i
  let r := (⟪a i, y⟫ - b i) / (⟪a i, y⟫ - ⟪a i, p⟫)
  let s := (b i - ⟪a i, p⟫) / (⟪a i, y⟫ - ⟪a i, p⟫)
  have hd := sub_pos.mpr (hl.trans hv)
  have hr : 0 < r := div_pos (sub_pos.mpr hv) hd
  have hs : 0 < s := div_pos (sub_pos.mpr hl) hd
  have hrs : r + s = 1 := by
    unfold r s
    rw [← add_div, div_eq_iff hd.ne']
    ring
  let x := r • p + s • y
  have he : ⟪a i, x⟫ = b i := by
    simp only [x, inner_add_right, real_inner_smul_right, r, s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  have hk : ∀ j, j ≠ i → ⟪a j, x⟫ < b j := by
    intro j hj
    have ht := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h.strict hc hp j) hr)
      (mul_le_mul_of_nonneg_left (ho j hj) hs.le)
    rw [← add_mul, hrs, one_mul] at ht
    simpa only [x, inner_add_right, real_inner_smul_right] using ht
  refine ⟨x, (h.1 x).mpr ⟨(affineSpan ℝ P).convex
    (subset_affineSpan ℝ P (intrinsicInterior_subset hp)) hy hr.le hs.le hrs, ?_⟩, he, hk⟩
  intro j
  by_cases e : j = i
  · subst j
    exact he.le
  exact (hk j e).le

omit [FiniteDimensional ℝ V] in
private theorem step {x v : V} (hx : x ∈ P) (hv : v ∈ affineDirection P)
    (he : ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  obtain ⟨t, ht', hk⟩ :=
    (ht.eventually (eventually_strict_inactive (((h.1 x).mp hx).2))).exists_gt
  refine ⟨t, ht', (h.1 _).mpr ⟨?_, ?_⟩⟩
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineDirection P).smul_mem t hv)
      (subset_affineSpan ℝ P hx)
  intro i
  by_cases hi : i ∈ activeIndices a b x
  · rw [inner_add_right, real_inner_smul_right, he i hi, mul_zero, add_zero]
    exact ((h.1 _).mp hx).2 i
  exact (hk i hi).le

omit [FiniteDimensional ℝ V] in
theorem row_face (hc : Convex ℝ P) (i : ι) :
    IsFace P {x ∈ P | ⟪a i, x⟫ = b i} := by
  constructor
  · intro x hx y hy r s hr hs hrs
    refine ⟨hc hx.1 hy.1 hr hs hrs, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hx.2, hy.2, ← add_mul, hrs, one_mul]
  · refine ⟨fun _ hx => hx.1, ?_⟩
    rintro x hx y hy _ hz ⟨r, s, hr, hs, hrs, rfl⟩
    refine ⟨hx, (((h.1 x).mp hx).2 i).eq_or_lt.resolve_right ?_⟩
    intro hl
    have ht := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl hr)
      (mul_le_mul_of_nonneg_left (((h.1 y).mp hy).2 i) hs.le)
    rw [← add_mul, hrs, one_mul, ← real_inner_smul_right, ← real_inner_smul_right,
      ← inner_add_right, hz.2] at ht
    exact lt_irrefl _ ht

theorem row_facet (hc : Convex ℝ P) (hn : P.Nonempty) (i : ι) :
    IsFacet P {x ∈ P | ⟪a i, x⟫ = b i} := by
  obtain ⟨x, hx, he, ho⟩ := h.crossing hc hn i
  let R := {z ∈ P | ⟪a i, z⟫ = b i}
  have hxR : x ∈ R := ⟨hx, he⟩
  have hnR : R.Nonempty := ⟨x, hxR⟩
  have hpR : R ≠ P := by
    obtain ⟨p, hp⟩ := relativeInterior_nonempty P hc hn
    intro e
    have hr : p ∈ R := e.symm ▸ (intrinsicInterior_subset hp : p ∈ P)
    exact (h.strict hc hp i).ne hr.2
  have hf := h.row_face hc i
  refine ⟨hf, hnR, hpR, Nat.le_antisymm (hf.dim_lt hc hnR hpR) ?_⟩
  let L := affineDirection P
  let f : L →ₗ[ℝ] ℝ := (innerSL ℝ (a i)).toLinearMap.comp L.subtype
  have hk : f.ker.map L.subtype ≤ affineDirection R := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ⟪a i, (v : V)⟫ = 0 := hv
    obtain ⟨t, ht, hw⟩ := h.step hx v.property (by
      intro j hj
      by_cases e : j = i
      · subst j
        exact hv'
      exact ((ho j e).ne hj).elim)
    have hw' : x + t • (v : V) ∈ R := by
      refine ⟨hw, ?_⟩
      rw [inner_add_right, real_inner_smul_right, hv', mul_zero, add_zero, he]
    apply (Submodule.smul_mem_iff _ ht.ne').mp
    have hm := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ R hw')
      (subset_affineSpan ℝ R hxR)
    simp only [vsub_eq_sub, add_sub_cancel_left] at hm
    exact hm
  have hk' : Module.finrank ℝ f.ker ≤ affineDim R :=
    (Submodule.equivMapOfInjective L.subtype L.subtype_injective f.ker).finrank_eq.trans_le
      (Submodule.finrank_mono hk)
  have hr : Module.finrank ℝ f.range ≤ 1 :=
    f.range.finrank_le.trans_eq (Module.finrank_self ℝ)
  change Module.finrank ℝ L ≤ affineDim R + 1
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add hk' hr

theorem contained_in_row (hc : Convex ℝ P) (hf : IsFace P F)
    (hn : F.Nonempty) (hne : F ≠ P) : ∃ i, F ⊆ {x ∈ P | ⟪a i, x⟫ = b i} := by
  obtain ⟨x, hx⟩ := relativeInterior_nonempty F hf.1 hn
  have hxP := hf.2.subset (intrinsicInterior_subset hx)
  by_cases ha : (activeIndices a b x).Nonempty
  · obtain ⟨i, hi⟩ := ha
    exact ⟨i, hf.subset_of_intrinsicInterior_mem (h.row_face hc i) hx ⟨hxP, hi⟩⟩
  have hi : x ∈ intrinsicInterior ℝ P := by
    apply (mem_relativeInterior_iff_extendible P hc x hxP).mpr
    intro y hy
    exact h.step hxP (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hxP)
      (subset_affineSpan ℝ P hy)) (fun i he => (ha ⟨i, he⟩).elim)
  have hh : IsFace P P := ⟨hc, IsExtreme.rfl⟩
  exact (hne (Set.Subset.antisymm hf.2.subset
    (hh.subset_of_intrinsicInterior_mem hf hi (intrinsicInterior_subset hx)))).elim

end IsIrredundantPresentation

theorem facet_bijection (hp : IsPolyhedron P) (hn : P.Nonempty)
    (h : IsIrredundantPresentation P a b) :
    Set.BijOn (fun i => {x ∈ P | ⟪a i, x⟫ = b i}) Set.univ {F | IsFacet P F} := by
  refine ⟨fun i _ => h.row_facet hp.convex hn i, ?_, ?_⟩
  · intro i _ j _ e
    obtain ⟨x, hx, he, ho⟩ := h.crossing hp.convex hn i
    change {x ∈ P | ⟪a i, x⟫ = b i} = {x ∈ P | ⟪a j, x⟫ = b j} at e
    have hj : x ∈ {x ∈ P | ⟪a j, x⟫ = b j} := e ▸
      (show x ∈ {x ∈ P | ⟪a i, x⟫ = b i} from ⟨hx, he⟩)
    exact (by_contra fun ne => (ho j (Ne.symm ne)).ne hj.2)
  · rintro F ⟨hf, hnF, hne, hd⟩
    obtain ⟨i, hs⟩ := h.contained_in_row hp.convex hf hnF hne
    refine ⟨i, trivial, ?_⟩
    obtain ⟨hg, _, _, hd'⟩ := h.row_facet hp.convex hn i
    apply Eq.symm
    by_contra ne
    have hlt := (face_nested hg hf hs).dim_lt hg.1 hnF ne
    exact (Nat.ne_of_lt hlt) (Nat.add_right_cancel (hd.trans hd'.symm))

theorem exists_containing_facet (hp : IsPolyhedron P) (hf : IsFace P F)
    (hn : F.Nonempty) (hne : F ≠ P) : ∃ G, IsFacet P G ∧ F ⊆ G := by
  have hc := hp.convex
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  obtain ⟨S, h⟩ := delete_redundant_rows (a := a) (b := b) (P := rowPolyhedron a b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx, hx⟩, fun hx => hx.2⟩)
  obtain ⟨i, hs⟩ := h.contained_in_row hc hf hn hne
  exact ⟨_, h.row_facet hc (hn.mono hf.2.subset) i, hs⟩

end A056.Geometry
