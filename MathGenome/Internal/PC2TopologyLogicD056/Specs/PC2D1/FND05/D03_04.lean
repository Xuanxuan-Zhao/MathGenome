import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMCantorCover

namespace PC2D1.FND05.D03_04
open PC2D1.FND04 TwoSort RM RMTrees RMCantorCover

/-- No pair of endpoint graphs gives a rational open cover of the coded
unit interval for which every finite initial segment fails to cover. -/
def compactness : Formula :=
  (Formula.exSet 2 (.exSet 3 (.conj (intervals 2 3)
    (.conj (covers 2 3 4) (finiteCover 2 3 4).neg)))).neg

def Expected.equivalence : Prop :=
  Derives RCA0 (.iff weakKonig.val compactness)

end PC2D1.FND05.D03_04
