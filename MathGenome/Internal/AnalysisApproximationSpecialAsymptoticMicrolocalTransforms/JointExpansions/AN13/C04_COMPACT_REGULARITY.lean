import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory

namespace JointExpansions.AN13

/-- AN-13, Lemma 4.2. The inner and outer sets share one error bound. -/
theorem compactRegularity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    (∀ (E : Set X), MeasurableSet E → ∀ ε : ℝ, 0 < ε →
      ∃ F G : Set X, IsClosed F ∧ F ⊆ E ∧ E ⊆ G ∧ IsOpen G ∧
        μ (G \ F) < ENNReal.ofReal ε) ∧ Measure.Regular μ := by
  haveI : Measure.Regular μ :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  refine ⟨?_, inferInstance⟩
  intro E hE ε hε
  have hδ := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨F, hFE, hF, hin⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top μ E) hδ
  obtain ⟨G, hEG, hG, _, hout⟩ := hE.exists_isOpen_sdiff_lt (measure_ne_top μ E) hδ
  refine ⟨F, G, hF.isClosed, hFE, hEG, hG, ?_⟩
  calc
    μ (G \ F) ≤ μ ((E \ F) ∪ (G \ E)) := by
      apply measure_mono
      intro x hx
      exact (em (x ∈ E)).elim (fun h => Or.inl ⟨h, hx.2⟩) (fun h => Or.inr ⟨hx.1, h⟩)
    _ ≤ μ (E \ F) + μ (G \ E) := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hin hout
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end JointExpansions.AN13
