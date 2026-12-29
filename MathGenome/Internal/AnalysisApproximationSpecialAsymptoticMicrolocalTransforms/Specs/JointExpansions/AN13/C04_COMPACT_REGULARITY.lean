import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory

namespace Specs.JointExpansions.AN13

def compactRegularity : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    (∀ (E : Set X), MeasurableSet E → ∀ ε : ℝ, 0 < ε →
      ∃ F G : Set X, IsClosed F ∧ F ⊆ E ∧ E ⊆ G ∧ IsOpen G ∧
        μ (G \ F) < ENNReal.ofReal ε) ∧ Measure.Regular μ

end Specs.JointExpansions.AN13
