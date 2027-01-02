import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.AlongClosed
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimTest
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

namespace PC2D1.TOP01.AlongClosed
open TopologicalSpace Covers DimValue
universe u v

theorem refineAlongClosed {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    (E : Set X) (hE : IsClosed E) (n : ℕ)
    (hd : letI : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
          Dim E ≤ ((n : ℤ) : WithTop ℤ))
    {ι : Type v} [Finite ι] (A : ι → Set X) (ha : OpenCover A) :
    ∃ (k : ℕ) (V : Fin k → Set X), OpenCover V ∧ Refines V A ∧
      OrderLE (fun j => (Subtype.val : E → X) ⁻¹' V j) (n + 1) := by
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  let R := fun i => (Subtype.val : E → X) ⁻¹' A i
  have hr : OpenCover R :=
    ⟨fun x => ha.1 x.val, fun i => (ha.2 i).preimage continuous_subtype_val⟩
  obtain ⟨m, B, hb, href, hm⟩ := (DimTest.dimLE_iff_finite_refinements E n).mp
    ((DimTest.dim_le_iff E n).mp hd) ι R hr
  have liftOpen (j : Fin m) : ∃ O : Set X, IsOpen O ∧ (Subtype.val : E → X) ⁻¹' O = B j :=
    isOpen_induced_iff.mp (hb.2 j)
  let O := fun j => (liftOpen j).choose
  let a := fun j => (href j).choose
  have trace (j : Fin m) (x : E) : x.val ∈ O j ↔ x ∈ B j :=
    Set.ext_iff.mp (liftOpen j).choose_spec.2 x
  -- The sum retains the indices even when two lifted sets coincide.
  let W : Fin m ⊕ ι → Set X := Sum.elim (fun j => O j ∩ A (a j)) (fun i => A i \ E)
  have hw : OpenCover W := by
    constructor
    · intro x
      by_cases hx : x ∈ E
      · obtain ⟨j, hj⟩ := hb.1 ⟨x, hx⟩
        exact ⟨.inl j, (trace j ⟨x, hx⟩).mpr hj, (href j).choose_spec hj⟩
      · obtain ⟨i, hi⟩ := ha.1 x
        exact ⟨.inr i, hi, hx⟩
    · rintro (j | i)
      · exact (liftOpen j).choose_spec.1.inter (ha.2 (a j))
      · exact (ha.2 i).sdiff hE
  have hwa : Refines W A := by
    rintro (j | i)
    · exact ⟨a j, Set.inter_subset_right⟩
    · exact ⟨i, Set.sdiff_subset⟩
  have bound : OrderLE (fun j => (Subtype.val : E → X) ⁻¹' W j) (n + 1) := by
    intro x s hs
    have empty : s.toRight = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (hs (.inr i) (Finset.mem_toRight.mp hi)).2 x.property
    rw [← Finset.card_toLeft_add_card_toRight, empty, Finset.card_empty, Nat.add_zero]
    exact hm x s.toLeft fun j hj =>
      (trace j x).mp (hs (.inl j) (Finset.mem_toLeft.mp hj)).1
  let := Fintype.ofFinite ι
  obtain ⟨k, e, _, ho, hf, _, _⟩ := finite_reindex W A
  exact ⟨k, W ∘ e, ho.mpr hw, hf.mpr hwa, bound.comp_embedding e.toEmbedding⟩

end PC2D1.TOP01.AlongClosed
