import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMOracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMProjection
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMAcaBridge

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMProjection RMOracle

/-- Universal closure of jump existence, allowing any names for the
oracle and fresh output. The diagonal machine index occupies slot zero. -/
def jumps : Theory :=
  {s | ∃ u v, v ∉ (diagonal u).fs ∧ s = comprehension 0 v (diagonal u)}

namespace Expected
def rangesAndJumps : Prop :=
  equivalentOver RCA0 arithmeticComprehension ranges ∧
  equivalentOver RCA0 arithmeticComprehension jumps ∧
  equivalentOver RCA0 ranges jumps ∧
  (∀ a : Formula, Derives ACA0 a ↔ Derives ACA a)
end Expected
end PC2D1.FND05.D03
