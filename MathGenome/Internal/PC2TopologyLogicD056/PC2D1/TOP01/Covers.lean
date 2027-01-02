import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers

namespace PC2D1.TOP01.Covers
universe u v w
variable {X : Type u} {ι : Type v} {κ : Type w}
open scoped Classical

-- Transparent bindings to the shared definitions in Specs.
namespace Impl
abbrev IsCover (U : ι → Set X) := Covers.IsCover U
abbrev OpenCover [TopologicalSpace X] (U : ι → Set X) := Covers.OpenCover U
abbrev Refines (V : κ → Set X) (U : ι → Set X) := Covers.Refines V U
abbrev OrderLE (U : ι → Set X) (r : ℕ) := Covers.OrderLE U r
abbrev setFamily (S : Set (Set X)) := Covers.setFamily S
end Impl

theorem orderLE_iff_card [Fintype ι] (U : ι → Set X) (r : ℕ) :
    OrderLE U r ↔ ∀ x, (Finset.univ.filter fun i => x ∈ U i).card ≤ r := by
  constructor
  · exact fun h x => h x _ fun _ hi => (Finset.mem_filter.mp hi).2
  · intro h x s hs
    exact (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩).trans (h x)

theorem OrderLE.comp_embedding {U : ι → Set X} {r : ℕ} (h : OrderLE U r)
    (f : κ ↪ ι) : OrderLE (U ∘ f) r := by
  intro x s hs
  rw [← Finset.card_map f]
  apply h
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact hs j hj

theorem orderLE_comp_equiv (U : ι → Set X) (e : κ ≃ ι) (r : ℕ) :
    OrderLE (U ∘ e) r ↔ OrderLE U r := by
  refine ⟨fun h => ?_, fun h => h.comp_embedding e.toEmbedding⟩
  have h' : OrderLE ((U ∘ e) ∘ e.symm) r := h.comp_embedding e.symm.toEmbedding
  simpa [Function.comp_def] using h'

theorem finite_reindex [TopologicalSpace X] [Finite ι]
    (U : ι → Set X) (W : κ → Set X) :
    ∃ (m : ℕ) (e : Fin m ≃ ι),
      (IsCover (U ∘ e) ↔ IsCover U) ∧
      (OpenCover (U ∘ e) ↔ OpenCover U) ∧
      (Refines (U ∘ e) W ↔ Refines U W) ∧
      (Refines W (U ∘ e) ↔ Refines W U) ∧
      ∀ r, OrderLE (U ∘ e) r ↔ OrderLE U r := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have hc : IsCover (U ∘ e) ↔ IsCover U :=
    forall_congr' fun x => (e.surjective.exists (p := fun i => x ∈ U i)).symm
  refine ⟨_, e, hc, and_congr hc ?_, ?_, ?_, orderLE_comp_equiv U e⟩
  · exact (e.surjective.forall (p := fun i => IsOpen (U i))).symm
  · exact (e.surjective.forall (p := fun i => ∃ j, U i ⊆ W j)).symm
  · exact forall_congr' fun j => (e.surjective.exists (p := fun i => W j ⊆ U i)).symm

theorem finite_subcover [TopologicalSpace X] (h : IsCompact (Set.univ : Set X))
    (U : ι → Set X) (ho : OpenCover U) :
    ∃ t : Finset ι, ∀ x, ∃ i ∈ t, x ∈ U i := by
  obtain ⟨t, ht⟩ := h.elim_finite_subcover U ho.2 fun x _ => Set.mem_iUnion.mpr (ho.1 x)
  refine ⟨t, fun x => ?_⟩
  simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ x)

theorem compact_iff (X : Type u) [TopologicalSpace X] :
    IsCompact (Set.univ : Set X) ↔
    ∀ {ι : Type u} (U : ι → Set X), OpenCover U → ∃ t : Finset ι, ∀ x, ∃ i ∈ t, x ∈ U i := by
  refine ⟨fun h _ => finite_subcover h, fun h => isCompact_of_finite_subcover ?_⟩
  intro ι U ho hc
  obtain ⟨t, ht⟩ := h U ⟨fun x => Set.mem_iUnion.mp (hc (Set.mem_univ x)), ho⟩
  refine ⟨t, fun x _ => ?_⟩
  simpa only [Set.mem_iUnion, exists_prop] using ht x

end PC2D1.TOP01.Covers
