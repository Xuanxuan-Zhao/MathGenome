import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks.IterationSpec
open FND04.PairData

def recursion : Prop := ∀ g h : Family, Generated g → Generated h →
  Generated (fun X z => iteration g h X (fstT z) (sndT z))

def minimization : Prop := ∀ g : Family, Generated g → Generated (search g)

end PC2D1.FND05.OracleBlocks.IterationSpec
