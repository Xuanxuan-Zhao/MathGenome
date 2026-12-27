import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_05
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open MeasureTheory
namespace JointAnalysis.AN03.D04_07

universe u

/-- AN03-D04-07. The induced outer measure realizes the Borel infimum. -/
theorem outerMeasure_capacity :
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    (∀ E : Set X, μ.toOuterMeasure E =
      ⨅ (B : Set X) (_ : E ⊆ B) (_ : MeasurableSet B), μ B) ∧
    IsCapacity μ.toOuterMeasure ∧
    (∀ B : Set X, MeasurableSet B → μ.toOuterMeasure B = μ B) ∧
    (∀ E : Set X, ∃ B : Set X, E ⊆ B ∧ MeasurableSet B ∧ μ B = μ.toOuterMeasure E) := by

  intro X _ _ _ μ _
  refine ⟨fun E => measure_eq_iInf (μ := μ) E, ?_, fun _ _ => rfl, ?_⟩
  · refine ⟨measure_empty, fun _ _ h => measure_mono h, ?_, ?_⟩
    · intro E hE
      exact hE.measure_iUnion (μ := μ)
    · intro K _
      change μ K = sInf (μ '' {U : Set X | K ⊆ U ∧ IsOpen U})
      apply le_antisymm
      · apply le_sInf
        rintro _ ⟨U, ⟨hKU, _⟩, rfl⟩
        exact measure_mono hKU
      · conv_rhs => rw [K.measure_eq_iInf_isOpen μ]
        exact le_iInf fun U => le_iInf fun hKU => le_iInf fun hU =>
          sInf_le ⟨U, ⟨hKU, hU⟩, rfl⟩
  · intro E
    exact ⟨toMeasurable μ E, subset_toMeasurable μ E, measurableSet_toMeasurable μ E,
      measure_toMeasurable (μ := μ) E⟩

end JointAnalysis.AN03.D04_07
