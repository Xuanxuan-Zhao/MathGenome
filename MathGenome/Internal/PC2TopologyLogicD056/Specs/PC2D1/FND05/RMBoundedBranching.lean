import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMBoundedBranching
open PC2D1.FND04.TwoSort RM RMTrees

def boundedPaths : Sentence :=
  close (.imp (.conj (infiniteTree 0) (levelBounded 0 1)) (.exSet 2 (path 0 2)))

def Expected.equivalence : Prop :=
  Derives RCA0 (.iff weakKonig.val boundedPaths.val)

end PC2D1.FND05.RMBoundedBranching
