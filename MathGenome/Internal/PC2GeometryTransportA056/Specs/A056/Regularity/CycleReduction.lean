import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralLimitData

open TopologicalSpace

namespace A056.CycleReductionSpec

def reduction : Prop :=
  ∀ {N : ℕ} {m : ℤ}, 0 < m → ClosureInDegree N (m - 1) →
    (∀ (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m),
      CycleLimitData S T → IsIntegerRectifiable T) →
    ClosureInDegree N m

end A056.CycleReductionSpec
