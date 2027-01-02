import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMBranching
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMBoundedBranching

namespace PC2D1.FND05.D03

theorem twoMeaningsOfBinaryBranching : Expected.twoMeaningsOfBinaryBranching :=
  ⟨RMBranching.branching.1, RMBranching.branching.2, RMBoundedBranching.equivalence⟩

end PC2D1.FND05.D03
