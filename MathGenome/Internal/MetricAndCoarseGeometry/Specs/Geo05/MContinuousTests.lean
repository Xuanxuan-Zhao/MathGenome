import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy

open MeasureTheory

namespace Specs.Geo05

universe u

/-- A bounded Borel test with positive lower bound admits a continuous test
with the same bounds and arbitrarily close power entropy test value. -/
def ContinuousPowerEntropyTestApproximation : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]
    (p : ℝ), 0 < p → p < 1 →
    ∀ (h : X → ℝ) (ε R : ℝ), Measurable h → 0 < ε → ε ≤ R →
    (∀ x, ε ≤ h x ∧ h x ≤ R) →
    ∀ δ : ℝ, 0 < δ →
      ∃ g : X → ℝ, Continuous g ∧ (∀ x, ε ≤ g x ∧ g x ≤ R) ∧
        |powerEntropyTest p g μ m - powerEntropyTest p h μ m| < δ

end Specs.Geo05
