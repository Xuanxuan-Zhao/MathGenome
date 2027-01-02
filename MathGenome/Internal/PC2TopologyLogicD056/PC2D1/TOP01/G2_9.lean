import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_9
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.AvoidSpans

namespace PC2D1.TOP01

/-- Choose points in simultaneous linear and affine general position (TOP-01, 2.9). -/
theorem generalPosition {N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Finite ι]
    (O : ι → Set (Fin N → ℝ)) (ho : ∀ i, IsOpen (O i)) (hne : ∀ i, (O i).Nonempty) :
    ∃ v : ι → Fin N → ℝ, (∀ i, v i ∈ O i) ∧
      (∀ s : Finset ι, s.card ≤ N → LinearIndepOn ℝ v (s : Set ι)) ∧
      (∀ s : Finset ι, s.card ≤ N + 1 → AffineIndepOn ℝ v (s : Set ι)) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, ∃ v : ι → Fin N → ℝ, (∀ i ∈ t, v i ∈ O i) ∧
      (∀ s ⊆ t, s.card ≤ N → LinearIndepOn ℝ v (s : Set ι)) ∧
      (∀ s ⊆ t, s.card ≤ N + 1 → AffineIndepOn ℝ v (s : Set ι)) by
    obtain ⟨v, hv, hl, ha⟩ := this Finset.univ
    exact ⟨v, fun i => hv i (Finset.mem_univ _), fun s => hl s (Finset.subset_univ _),
      fun s => ha s (Finset.subset_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_, ?_⟩
    · intro s hs _
      rw [Finset.subset_empty.mp hs, Finset.coe_empty]
      exact linearIndepOn_empty _ _
    · intro s hs _
      rw [Finset.subset_empty.mp hs, Finset.coe_empty]
      exact affineIndepOn_empty _ _
  | @insert i t hi ih =>
    obtain ⟨v, hv, hl, ha⟩ := ih
    -- The values outside t are arbitrary. Avoiding their spans too is harmless.
    obtain ⟨x, hx, _, xl, xa⟩ := avoidSpans hN v (O i) (ho i) (hne i)
    let w := Function.update v i x
    have wi : w i = x := Function.update_self ..
    have eq : Set.EqOn v w (t : Set ι) := by
      intro j hj
      exact (Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) x v).symm
    have sub (s : Finset ι) (hs : s ⊆ insert i t) : s.erase i ⊆ t := by
      intro j hj
      obtain ⟨hne', hj'⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (hs hj')).resolve_left hne'
    have agree (s : Finset ι) (hs : s ⊆ insert i t) :
        Set.EqOn v w (s.erase i : Set ι) := eq.mono (Finset.coe_subset.mpr (sub s hs))
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [wi]
      · rw [← eq hj]
        exact hv j hj
    · intro s hs hc
      have h := (hl _ (sub s hs) ((Finset.card_le_card (Finset.erase_subset i s)).trans hc)).congr
        (agree s hs)
      by_cases his : i ∈ s
      · rw [← Finset.insert_erase his, Finset.coe_insert]
        apply h.insert
        rw [wi, ← (agree s hs).image_eq]
        exact xl _ (by rw [Finset.card_erase_of_mem his]; omega)
      · rwa [Finset.erase_eq_of_notMem his] at h
    · intro s hs hc
      have h := (ha _ (sub s hs) ((Finset.card_le_card (Finset.erase_subset i s)).trans hc)).congr
        (agree s hs)
      by_cases his : i ∈ s
      · rw [← Finset.insert_erase his, Finset.coe_insert]
        apply h.insert
        rw [wi, ← (agree s hs).image_eq]
        rcases (s.erase i).eq_empty_or_nonempty with he | hn
        · simp [he, AffineSubspace.notMem_bot]
        · exact xa _ hn (by rw [Finset.card_erase_of_mem his]; omega)
      · rwa [Finset.erase_eq_of_notMem his] at h

end PC2D1.TOP01
