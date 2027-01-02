import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04.PairData

def Spec.blockParameters : Prop :=
  ∀ f : Family, Block f → ∃ k : ℕ → ℕ, Primrec k ∧
    ∀ d X x, phi (k d) X x = f X (pairT d x)

end PC2D1.FND05.OracleBlocks
