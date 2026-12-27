import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GoodSet
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open MeasureTheory
universe u v
namespace Specs.JointAnalysis.AN08

/-- Approximation in variation in the dentability implication of AN08-D02-06. -/
def DensityApprox : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C) →
    ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (m : VectorMeasure Ω X),
      m.variation ≤ ν → ∀ ε : ℝ, 0 < ε →
      ∃ f : Ω → X, StronglyMeasurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ Integrable f ν ∧
        (∀ A, MeasurableSet A → ‖m A - ∫ x in A, f x ∂ν‖ ≤ ε * ν.real A) ∧
        (m - ν.withDensityᵥ f).variation ≤ ENNReal.ofReal ε • ν

end Specs.JointAnalysis.AN08
