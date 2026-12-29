import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

open MeasureTheory Metric
open scoped ENNReal

namespace A056.BallStratumComparisonSpec

def comparison : Prop :=
  ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
    ∀ (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] {A F : Set (E n)},
    Bornology.IsBounded A → MeasurableSet A → MeasurableSet F → F ⊆ A →
    ∀ {a C : ℝ≥0∞} {r₀ : ℝ}, 0 < a → a ≤ C → C < ∞ → 0 < r₀ →
    (∀ x ∈ A, ∀ r : ℝ, 0 < r → r < r₀ →
      a * ω m * ENNReal.ofReal r ^ m ≤ μ (ball x r) ∧
      μ (ball x r) ≤ C * ω m * ENNReal.ofReal r ^ m) →
    a * H m F ≤ μ F ∧ μ F ≤ 2 ^ m * C * H m F

end A056.BallStratumComparisonSpec
