import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralLimitData

namespace A056.GeometricClosureSpec

/-- Geometric integrality of a compactly supported normal weak limit in Theorem 6.9. -/
def closure : Prop := ∀ (N : ℕ) (m : ℤ), ClosureInDegree N m

end A056.GeometricClosureSpec
