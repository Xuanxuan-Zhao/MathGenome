import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn

open MeasureTheory Set

namespace JointAnalysis.AN08

/-- A maximal disjoint family of good sets covers almost everywhere
in the dentability argument of AN08-D02-06. -/
theorem goodCover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Set (Set Ω))
    (hG : ∀ F ∈ G, MeasurableSet F ∧ 0 < μ F)
    (hsub : ∀ E : Set Ω, MeasurableSet E → 0 < μ E → ∃ F ∈ G, F ⊆ E) :
    ∃ D ⊆ G, D.Countable ∧ D.Pairwise Disjoint ∧ μ (⋃₀ D)ᶜ = 0 := by
  let S := {D : Set (Set Ω) | D ⊆ G ∧ D.Pairwise Disjoint}
  obtain ⟨D, hD, hmax⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset (fun d hd => (hc hd).1), ?_⟩,
      fun d hd => subset_sUnion_of_mem hd⟩
    exact (pairwise_sUnion hchain.directedOn).2 fun d hd => (hc hd).2)
  have hm : ∀ F ∈ D, MeasurableSet F := fun F hF => (hG F (hD.1 hF)).1
  have hc : D.Countable := by
    have hp := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (As := fun F : D => F.val) (fun F => hm _ F.property) hD.2.subtype
    exact countable_coe_iff.mp (countable_univ_iff.mp
      (hp.mono fun F _ => (hG _ (hD.1 F.property)).2))
  refine ⟨D, hD.1, hc, hD.2, ?_⟩
  by_contra h
  obtain ⟨F, hF, hrest⟩ := hsub _ (MeasurableSet.sUnion hc hm).compl (pos_of_ne_zero h)
  have hi : insert F D ∈ S := by
    refine ⟨insert_subset hF hD.1, pairwise_insert_of_symm.mpr ⟨hD.2, ?_⟩⟩
    intro B hB _
    exact Set.disjoint_left.mpr fun _ hx hy => hrest hx (subset_sUnion_of_mem hB hy)
  have hFD : F ∈ D := hmax hi (subset_insert F D) (mem_insert F D)
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hG F hF).2.ne'
  exact hrest hx (subset_sUnion_of_mem hFD hx)

end JointAnalysis.AN08
