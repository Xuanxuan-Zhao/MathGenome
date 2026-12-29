import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

namespace A056

/-- Outer volume bound for arbitrary sets of finite diameter. -/
def isodiametricSpec : Prop :=
  ∀ {d : ℕ} (A : Set (E d)), Bornology.IsBounded A →
    lebesgueVolume d A ≤ ω d * ENNReal.ofReal (Metric.diam A / 2) ^ d

end A056
