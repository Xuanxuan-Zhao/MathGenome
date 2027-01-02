import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactData

namespace PC2D1.FND05.NetCoverage
open MetricNames CompactData
universe u

def equivalenceSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] (a : ℕ → X), Presentation a →
    (HasNets a ↔ CompactAndEnumerable a) ∧
    (HasNets a ↔ SemidecidableCoverage a)

end PC2D1.FND05.NetCoverage
