import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMBranching
open PC2D1.FND04 TwoSort RM RMTrees

def pathsFor (condition : Nat → Formula) : Theory :=
  {close (.imp (.conj (infiniteTree 0) (condition 0)) (.exSet 1 (path 0 1)))}

def Expected.branching : Prop :=
  equivalentOver RCA0 arithmeticComprehension (pathsFor finitelyBranching) ∧
  equivalentOver RCA0 arithmeticComprehension (pathsFor atMostTwo)

end PC2D1.FND05.RMBranching
