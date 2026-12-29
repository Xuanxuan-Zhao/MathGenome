import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DyadicFlow

open MeasureTheory Set
open scoped ENNReal

namespace A056.Dyadic

def growthLimitSpec : Prop :=
  ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ n → ∀ K : Set (E n), IsCompact K →
    0 < H s K → ∃ ν : Measure (E n), IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν Kᶜ = 0 ∧
      ∀ x : E n, ∀ r : ℝ, 0 < r →
        ν (Metric.ball x r) ≤ (4 : ℝ≥0∞) ^ n * ENNReal.ofReal (2 * r) ^ s

end A056.Dyadic
