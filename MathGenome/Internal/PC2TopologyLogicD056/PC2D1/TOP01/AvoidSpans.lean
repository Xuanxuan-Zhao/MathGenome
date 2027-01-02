import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.AvoidSpans
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.AffineSubspace

namespace PC2D1.TOP01

private theorem affineFacts {N : ℕ} (A : AffineSubspace ℝ (Fin N → ℝ))
    (h : Module.finrank ℝ A.direction < N) :
    A ≠ ⊤ ∧ IsClosed (A : Set (Fin N → ℝ)) ∧ IsNowhereDense (A : Set (Fin N → ℝ)) := by
  have hp : A ≠ ⊤ := by
    intro he
    rw [he, AffineSubspace.direction_top, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at h
    exact lt_irrefl _ h
  have hc := A.isClosed_direction_iff.mp A.direction.closed_of_finiteDimensional
  refine ⟨hp, hc, hc.isNowhereDense_iff.mpr ?_⟩
  by_contra hn
  have ht := isOpen_interior.affineSpan_eq_top (Set.nonempty_iff_ne_empty.mpr hn)
  apply hp
  apply top_unique
  rw [← ht]
  exact (affineSpan_mono ℝ interior_subset).trans_eq A.affineSpan_coe

theorem smallLinearSpan {N : ℕ} (hN : 1 ≤ N) {ι : Type*} (v : ι → Fin N → ℝ)
    (s : Finset ι) (hs : s.card ≤ N - 1) :
    let L := Submodule.span ℝ (v '' (s : Set ι))
    Module.finrank ℝ L ≤ s.card ∧ L ≠ ⊤ ∧
      IsClosed (L : Set (Fin N → ℝ)) ∧ IsNowhereDense (L : Set (Fin N → ℝ)) := by
  intro L
  have hd : Module.finrank ℝ L ≤ s.card := by
    refine (finrank_span_le_ncard _ (s.finite_toSet.image v)).trans ?_
    simpa using (Set.ncard_image_le (f := v) s.finite_toSet)
  have hl : Module.finrank ℝ L < N := hd.trans_lt (by omega)
  have ha := affineFacts L.toAffineSubspace (by rwa [Submodule.toAffineSubspace_direction])
  refine ⟨hd, ?_, ha.2⟩
  intro he
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hl
  exact lt_irrefl _ hl

theorem smallAffineSpan {N : ℕ} {ι : Type*} (v : ι → Fin N → ℝ) (s : Finset ι)
    (hne : s.Nonempty) (hs : s.card ≤ N) :
    let A := affineSpan ℝ (v '' (s : Set ι))
    Module.finrank ℝ A.direction ≤ s.card - 1 ∧ A ≠ ⊤ ∧
      IsClosed (A : Set (Fin N → ℝ)) ∧ IsNowhereDense (A : Set (Fin N → ℝ)) := by
  classical
  intro A
  have hpos := Finset.card_pos.mpr hne
  have hd : Module.finrank ℝ A.direction ≤ s.card - 1 := by
    dsimp [A]
    rw [direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ v s (by omega)
  exact ⟨hd, affineFacts A (hd.trans_lt (by omega))⟩

/-- One choice in the induction for TOP-01, Lemma 2.9. -/
theorem avoidSpans {N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Finite ι] (v : ι → Fin N → ℝ)
    (O : Set (Fin N → ℝ)) (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, x ≠ 0 ∧
      (∀ s : Finset ι, s.card ≤ N - 1 → x ∉ Submodule.span ℝ (v '' (s : Set ι))) ∧
      (∀ s : Finset ι, s.Nonempty → s.card ≤ N → x ∉ affineSpan ℝ (v '' (s : Set ι))) := by
  classical
  let L (s : {s : Finset ι // s.card ≤ N - 1}) : Set (Fin N → ℝ) :=
    Submodule.span ℝ (v '' (s.val : Set ι))
  let A (s : {s : Finset ι // s.Nonempty ∧ s.card ≤ N}) : Set (Fin N → ℝ) :=
    affineSpan ℝ (v '' (s.val : Set ι))
  have hl : IsNowhereDense (⋃ s, L s) :=
    IsNowhereDense.iUnion fun s => (smallLinearSpan hN v s.val s.property).2.2.2
  have ha : IsNowhereDense (⋃ s, A s) :=
    IsNowhereDense.iUnion fun s => (smallAffineSpan v s.val s.property.1 s.property.2).2.2.2
  have hsub : ¬ O ⊆ (⋃ s, L s) ∪ (⋃ s, A s) := by
    intro h
    have hi := interior_maximal (h.trans subset_closure) ho
    exact (hne.mono hi).ne_empty (hl.union ha)
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hsub
  have hlin : ∀ s : Finset ι, s.card ≤ N - 1 → x ∉ Submodule.span ℝ (v '' (s : Set ι)) :=
    fun s hs hm => hout (.inl (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hm⟩))
  refine ⟨x, hx, ?_, hlin, ?_⟩
  · intro he
    exact hlin ∅ (by simp) (he.symm ▸ Submodule.zero_mem _)
  · exact fun s hn hs hm => hout (.inr (Set.mem_iUnion.mpr ⟨⟨s, hn, hs⟩, hm⟩))

end PC2D1.TOP01
