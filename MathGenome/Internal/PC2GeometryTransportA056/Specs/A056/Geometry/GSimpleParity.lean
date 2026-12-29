import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

namespace A056.Geometry.GSimpleParitySpec

def even : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {φ : Set (E n) → ℝ},
    IsContinuousInvariantValuation φ → IsSimpleValuation φ → IsEvenValuation φ

end A056.Geometry.GSimpleParitySpec
