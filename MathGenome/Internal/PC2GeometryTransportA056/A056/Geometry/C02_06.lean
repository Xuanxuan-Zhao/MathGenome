import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRecession
import Mathlib.Order.OrderIsoNat

open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry.C02_06
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P F G : Set V}

theorem facets : C02_06Spec.facets.{u} := by
  intro V _ _ _ ι _ a b P hp hn h
  exact facet_bijection hp hn h

theorem finite_faces (hp : IsPolyhedron P) : {S | IsFace P S}.Finite := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  let f := fun I : Set ι => {y ∈ rowPolyhedron a b | ∀ i ∈ I, ⟪a i, y⟫ = b i}
  apply ((Set.finite_range f).insert ∅).subset
  intro S hs
  change IsFace _ S at hs
  rcases S.eq_empty_or_nonempty with e | hn
  · exact Or.inl e
  obtain ⟨x, hx⟩ := relativeInterior_nonempty S hs.1 hn
  exact Or.inr ⟨activeIndices a b x, (face_eq_activeFace hs hx).symm⟩

theorem lattice : C02_06Spec.lattice.{u} := by
  intro V _ _ _ P hp _
  have top := isFace_self hp.convex
  refine ⟨finite_faces hp, isFace_empty P, top, ?_⟩
  intro F G hf hg
  let T := {K | IsFace P K ∧ F ∪ G ⊆ K}
  have ht : T.Nonempty := ⟨P, top, Set.union_subset hf.2.subset hg.2.subset⟩
  exact ⟨⟨hf.1.inter hg.1, hf.2.inter hg.2⟩, ⋂₀ T,
    ⟨convex_sInter fun _ h => h.1.1, isExtreme_sInter ht fun _ h => h.1.2⟩,
    Set.subset_sInter fun _ h => h.2, fun _ h s => Set.sInter_subset_of_mem ⟨h,s⟩⟩

private theorem span_le (hp : IsPolyhedron P) (hf : IsFace P F) (hn : F.Nonempty) :
    Submodule.span ℝ (lineality P) ≤ affineDirection F := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  obtain ⟨x, hx⟩ := relativeInterior_nonempty F hf.1 hn
  have xp := hf.2.subset (intrinsicInterior_subset hx)
  rw [face_eq_activeFace hf hx, Submodule.span_le]
  intro v hv
  have he : ∀ i, ⟪a i, v⟫ = 0 := by
    rw [lineality_rowPolyhedron a b ⟨x,xp⟩] at hv
    exact hv
  refine (activeFace_direction xp v).2 ⟨?_, fun i _ => he i⟩
  have hy := hv.1 x xp 1 zero_le_one
  have hm := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy)
    (subset_affineSpan ℝ _ xp)
  simpa [vsub_eq_sub, affineDirection] using hm

omit [FiniteDimensional ℝ V] in
private theorem recession_mono (hp : IsPolyhedron P) (s : F ⊆ P) (hn : F.Nonempty) :
    recessionCone F ⊆ recessionCone P := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  rw [recessionCone_rowPolyhedron a b (hn.mono s)]
  obtain ⟨x, hx⟩ := hn
  intro v hv i
  change ⟪a i, v⟫ ≤ 0
  by_contra! h
  obtain ⟨t, ht⟩ := exists_gt ((b i - ⟪a i, x⟫) / ⟪a i, v⟫)
  have ht0 := (div_nonneg (sub_nonneg.mpr (s hx i)) h.le).trans ht.le
  have hi := s (hv x hx t ht0) i
  rw [inner_add_right, real_inner_smul_right] at hi
  exact ((div_lt_iff₀ h).mp ht).not_ge (le_sub_iff_add_le'.mpr hi)

private theorem no_facet_full (hp : IsPolyhedron P) (hn : P.Nonempty)
    (h : ∀ K, ¬ IsFacet P K) : (affineSpan ℝ P : Set V) ⊆ P := by
  have hc := hp.convex
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  obtain ⟨S, hs⟩ := delete_redundant_rows (a := a) (b := b) (P := rowPolyhedron a b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx, hx⟩, fun hx => hx.2⟩)
  exact fun x hx => (hs.1 x).2 ⟨hx, fun i => (h _ (hs.row_facet hc hn i)).elim⟩

private theorem minimal_dim (hp : IsPolyhedron P) (hf : IsFace P F) (hn : F.Nonempty)
    (h : ∀ K, ¬ IsFacet F K) :
    affineDim F = Module.finrank ℝ (Submodule.span ℝ (lineality P)) := by
  have full := no_facet_full (face_polyhedral hp hf) hn h
  have sub : (affineDirection F : Set V) ⊆ recessionCone P := by
    apply Set.Subset.trans _ (recession_mono hp hf.2.subset hn)
    intro v hv x hx t _
    apply full
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineDirection F).smul_mem t hv)
      (subset_affineSpan ℝ F hx)
  have e : affineDirection F = Submodule.span ℝ (lineality P) :=
    le_antisymm (fun v hv => Submodule.subset_span
      (show v ∈ lineality P from ⟨sub hv, sub ((affineDirection F).neg_mem hv)⟩))
      (span_le hp hf hn)
  rw [← e]
  rfl

private theorem chain_dim (hp : IsPolyhedron P)
    (c : ℕ → {S // IsFace P S}) (h0 : (c 0).val = ∅) (n : ℕ)
    (h : ∀ i < n, c i ⋖ c (i+1)) :
    ((c n).val = ∅ ∧ n = 0) ∨ ((c n).val.Nonempty ∧
      n = affineDim (c n).val - Module.finrank ℝ (Submodule.span ℝ (lineality P)) + 1) := by
  induction n with
  | zero => exact Or.inl ⟨h0,rfl⟩
  | succ n ih =>
    have cov := h n (Nat.lt_succ_self n)
    have f := (c n).property
    have g := (c (n+1)).property
    have gn : (c (n+1)).val.Nonempty := by
      by_contra! em
      exact cov.1.not_ge (show (c (n+1)).val ⊆ (c n).val by rw [em]; exact Set.empty_subset _)
    refine Or.inr ⟨gn, ?_⟩
    have small : ∀ K, IsFacet (c (n+1)).val K → (c n).val ⊆ K → K = (c n).val := by
      intro K hk hs
      let k : {S // IsFace P S} := ⟨K, face_trans g hk.1⟩
      have e := (cov.eq_or_eq (c := k) hs hk.1.2.subset).resolve_right
        (fun e => hk.2.2.1 (congrArg Subtype.val e))
      exact congrArg Subtype.val e
    rcases ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) with ⟨he,hz⟩ | ⟨hn,hd⟩
    · have dim := minimal_dim hp g gn (by
        intro K hk
        have e := small K hk (by rw [he]; exact Set.empty_subset _)
        exact hk.2.1.ne_empty (e.trans he))
      omega
    · obtain ⟨K, hk, hs⟩ := exists_containing_facet (face_polyhedral hp g)
        (face_nested g f cov.le) hn (fun e => cov.1.ne (Subtype.ext e))
      have dim := hk.2.2.2
      rw [small K hk hs] at dim
      have le : Module.finrank ℝ (Submodule.span ℝ (lineality P)) ≤ affineDim (c n).val :=
        Submodule.finrank_mono (span_le hp f hn)
      omega

omit [FiniteDimensional ℝ V] in
private theorem bounded_dim (hn : P.Nonempty) (hb : Bornology.IsBounded P) :
    Module.finrank ℝ (Submodule.span ℝ (lineality P)) = 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hb
  have h0 : 0 ≤ R := by simpa using hR hx hx
  have e : Submodule.span ℝ (lineality P) = ⊥ := by
    apply le_bot_iff.mp
    rw [Submodule.span_le]
    intro v hv
    change v = 0
    by_contra ne
    have pos := norm_pos_iff.mpr ne
    obtain ⟨t, ht⟩ := exists_gt (R / ‖v‖)
    have ht0 := (div_nonneg h0 pos.le).trans ht.le
    have b := hR (hv.1 x hx t ht0) hx
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at b
    exact ((div_lt_iff₀ pos).mp ht).not_ge b
  rw [e, finrank_bot]

theorem ranks : C02_06Spec.ranks.{u} := by
  intro V _ _ _ P hp hn F n
  constructor
  · rintro ⟨c, h0, rfl, h⟩
    rcases chain_dim hp c h0 n h with he | ⟨hne, hd⟩
    · exact Or.inl he
    refine Or.inr ⟨hne, hd, fun ht => ?_⟩
    simpa [bounded_dim hn ht.2] using hd
  · intro h
    let _ : Finite {S // IsFace P S} := (finite_faces hp).to_subtype
    let e : {S // IsFace P S} := ⟨∅, isFace_empty P⟩
    have le : e ≤ F := Set.empty_subset _
    obtain ⟨c, h0, m, hm, hs⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le le
    have he : (c 0).val = ∅ := congrArg Subtype.val h0
    have hd := chain_dim hp c he m hs
    rw [hm] at hd
    have eq : n = m := by
      rcases hd with ⟨em,hm'⟩ | ⟨ne,hm'⟩ <;>
        rcases h with ⟨en,hn'⟩ | ⟨nn,hn',_⟩
      · exact hn'.trans hm'.symm
      · exact (nn.ne_empty em).elim
      · exact (ne.ne_empty en).elim
      · exact hn'.trans hm'.symm
    subst n
    exact ⟨c, he, hm, hs⟩

end A056.Geometry.C02_06
