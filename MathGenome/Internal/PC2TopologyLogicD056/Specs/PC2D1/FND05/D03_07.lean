import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMBranching
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMBoundedBranching

namespace PC2D1.FND05.D03
open PC2D1.FND04.TwoSort RM RMTrees RMBranching RMBoundedBranching

/-- FND05-D03-07. The first two principles quantify bounds or labels
inside the node quantifier. The last takes a total bounding graph. -/
def Expected.twoMeaningsOfBinaryBranching : Prop :=
  equivalentOver RCA0 arithmeticComprehension (pathsFor finitelyBranching) ∧
  equivalentOver RCA0 arithmeticComprehension (pathsFor atMostTwo) ∧
  Derives RCA0 (.iff weakKonig.val boundedPaths.val)

end PC2D1.FND05.D03
