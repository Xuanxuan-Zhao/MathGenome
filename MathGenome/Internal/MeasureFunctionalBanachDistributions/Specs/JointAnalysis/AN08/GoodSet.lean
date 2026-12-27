import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation

open MeasureTheory
universe u v
namespace Specs.JointAnalysis.AN08

/-- All vector averages on measurable subsets of positive measure. -/
def normalizedAverages {Ω : Type u} [MeasurableSpace Ω] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ν : Measure Ω) (m : VectorMeasure Ω X) (E : Set Ω) : Set X :=
  {x | ∃ A ⊆ E, MeasurableSet A ∧ 0 < ν A ∧ (ν.real A)⁻¹ • m A = x}

def ExistsGoodSet : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C) →
    ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (m : VectorMeasure Ω X),
      m.variation ≤ ν → ∀ ε : ℝ, 0 < ε →
      ∀ E : Set Ω, MeasurableSet E → 0 < ν E →
        ∃ F ⊆ E, MeasurableSet F ∧ 0 < ν F ∧ Metric.diam (normalizedAverages ν m F) < ε

end Specs.JointAnalysis.AN08
