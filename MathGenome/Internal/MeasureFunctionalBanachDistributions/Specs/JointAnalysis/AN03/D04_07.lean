import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_05
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory
namespace Specs.JointAnalysis.AN03.D04_07

universe u

/-- AN03-D04-07. The induced outer measure realizes the Borel infimum. -/
def outerMeasure_capacity : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    (∀ E : Set X, μ.toOuterMeasure E =
      ⨅ (B : Set X) (_ : E ⊆ B) (_ : MeasurableSet B), μ B) ∧
    IsCapacity μ.toOuterMeasure ∧
    (∀ B : Set X, MeasurableSet B → μ.toOuterMeasure B = μ B) ∧
    (∀ E : Set X, ∃ B : Set X, E ⊆ B ∧ MeasurableSet B ∧ μ B = μ.toOuterMeasure E)

end Specs.JointAnalysis.AN03.D04_07
