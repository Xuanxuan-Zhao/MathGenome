import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U047.Main

open MeasureTheory Set

namespace NotesR057.D11.U047

/-- R057-D11-047. The zero version and failure of finite domination. -/
theorem finiteVersionWithoutMajorant :
    Specs.NotesR057.D11.U047.finiteVersionWithoutMajorant := by
  let m : MeasurableSpace ℕ := ⊥
  let μ : Measure ℕ := 0
  have allSets (s : Set ℕ) :
      MeasurableSet[Specs.D11.Ch02.Completion.completedSpace_value μ] s := by
    change NullMeasurableSet s μ
    exact NullMeasurableSet.of_null (by simp [μ])
  have constant (h : ℕ → ℝ) (hh : @Measurable ℕ ℝ m (borel ℝ) h) (i j : ℕ) :
      h i = h j := by
    have bound (a b : ℕ) : h a ≤ h b := by
      apply le_of_not_gt
      intro hlt
      have ha : a ∈ h ⁻¹' Ioi (h b) := hlt
      have hb : b ∉ h ⁻¹' Ioi (h b) := lt_irrefl (h b)
      rcases MeasurableSpace.measurableSet_bot_iff.mp (hh (measurableSet_Ioi (a := h b))) with he | hu
      · rw [he] at ha
        exact ha
      · rw [hu] at hb
        exact hb (mem_univ _)
    exact le_antisymm (bound i j) (bound j i)
  refine ⟨allSets, fun _ _ => allSets _, measurable_const, ?_, constant, ?_⟩
  · exact ⟨univ, ⟨MeasurableSet.univ, by simp⟩, fun n hn => (hn (mem_univ n)).elim⟩
  · rintro ⟨h, hh, majorizes⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (h 0)
    exact hn.not_ge ((majorizes n).trans_eq (constant h hh n 0))

end NotesR057.D11.U047
