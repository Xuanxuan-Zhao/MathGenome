import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.MeasuredSets

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace JointAnalysis.AN08

/-- AN08-D02-03. Every measurable set can be approximated in measure
by members of any algebra generating the measurable space. -/
theorem measureApproximation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {𝒜 : Set (Set Ω)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : mΩ = MeasurableSpace.generateFrom 𝒜)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ∈ 𝒜, μ (A ∆ B) < ε := by
  have cover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
  obtain ⟨B, hB, hlt⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing cover hgen hA hε
  exact ⟨B, hB, by rwa [symmDiff_comm]⟩

end JointAnalysis.AN08
