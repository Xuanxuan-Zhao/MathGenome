import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_6

namespace PC2D1.TOP01
universe u v

/-- TOP-01, Lemma 1.6. A single positive diameter threshold works for the whole cover. -/
theorem lebesgueNumber {X : Type u} {ι : Type v} [MetricSpace X] [CompactSpace X]
    (U : ι → Set X) (hU : Covers.OpenCover U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set X, S.Nonempty → Metric.diam S < δ → ∃ i, S ⊆ U i := by
  have hc : (Set.univ : Set X) ⊆ ⋃ i, U i :=
    fun x _ => Set.mem_iUnion.mpr (hU.1 x)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU.2 hc
  refine ⟨δ, hδ, ?_⟩
  intro S hS hd
  have hb := isCompact_univ.isBounded.subset (Set.subset_univ S)
  obtain ⟨x, hx⟩ := hS
  obtain ⟨i, hi⟩ := hball x (Set.mem_univ x)
  exact ⟨i, fun _ hy => hi (Metric.mem_ball.mpr
    ((Metric.dist_le_diam_of_mem hb hy hx).trans_lt hd))⟩

end PC2D1.TOP01
