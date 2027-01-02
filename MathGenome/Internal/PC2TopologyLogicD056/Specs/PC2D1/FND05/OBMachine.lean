import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks.MachineSpec
open Oracle FND04.PairData

def simulateWith : Prop :=
  ∀ q : Family, Generated q → ∃ sim : Family, Generated sim ∧
    ∀ X d Y, (∀ n, q X (pairT d n) = Part.some (characteristic Y n)) →
      ∀ e x, sim X (pairT d (pairT e x)) = phi e Y x

def generatedInterpreter : Prop :=
  Generated (fun X z => phi (fstT z) X (sndT z))

def simulateProgram : Prop :=
  ∃ sim : Family, Generated sim ∧ ∀ X d Y, computes d X (characteristic Y) →
    ∀ e x, sim X (pairT d (pairT e x)) = phi e Y x

end PC2D1.FND05.OracleBlocks.MachineSpec
