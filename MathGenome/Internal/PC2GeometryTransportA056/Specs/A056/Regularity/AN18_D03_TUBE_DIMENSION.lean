import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AffineTubeNet
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open Metric

namespace A056.TubeDimensionSpec

/-- The affine plane b + range V may depend on both center and scale.
The dimensional constant is explicitly 16^N. -/
def tubeDimension : Prop :=
  ∀ {N k : ℕ} (A : Set (E N)) {r₀ η : ℝ},
    0 < r₀ → 0 < η → η < 1 / 16 →
    (∀ a ∈ A, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (b : E N) (V : G N k), ∀ x ∈ A ∩ ball a r, ‖perpProj V (x - b)‖ < η * r) →
    dimH A ≤ ENNReal.ofReal ((k : ℝ) + Real.log (16 ^ N) / |Real.log (4 * η)|)

end A056.TubeDimensionSpec
