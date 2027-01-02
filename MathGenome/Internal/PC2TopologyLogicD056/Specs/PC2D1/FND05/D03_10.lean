import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRamseyReverse
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSingletonRamsey
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05

namespace PC2D1.FND05.D03.Expected
open PC2D1.FND04 TwoSort RM

/-- External indices n,k give arity n+3 and k+2 colors. -/
def fixedRamsey : Prop :=
  (∀ n k : Nat, equivalentOver RCA0 arithmeticComprehension
    {close (RamseyReverse.ramsey n k)}) ∧
  (∀ k : Nat, 0 < k → Derives RCA0 (.allSet 0
    (.imp (RMSingletonRamsey.coloring k) (RMSingletonRamsey.solution k))))
end PC2D1.FND05.D03.Expected
