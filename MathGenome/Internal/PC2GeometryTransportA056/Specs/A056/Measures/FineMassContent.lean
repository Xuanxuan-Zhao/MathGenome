import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory Metric
open scoped ENNReal

namespace A056.FineMassContentSpec

/-- The local estimate of AN-18-01, proof of 4.7. Take d = n - 1 and
b = ω_d / 2 there. Only the mass in O enters the bound. -/
def fineMassContent : Prop :=
  ∀ {n d : ℕ} {μ : Measure (E n)} {A O : Set (E n)} {b : ℝ},
    0 < b → A ⊆ O → IsOpen O →
    (∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal b * ENNReal.ofReal r ^ d ≤ μ (ball x r)) →
    H d A ≤ c d * 10 ^ d * μ O / ENNReal.ofReal b

end A056.FineMassContentSpec
