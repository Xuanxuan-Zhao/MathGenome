import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSeparation

namespace PC2D1.FND05.D03_03
open RM RMTrees RMSeparation

def Expected.equivalence : Prop :=
  equivalentOver RCA0 {weakKonig} separation

end PC2D1.FND05.D03_03
