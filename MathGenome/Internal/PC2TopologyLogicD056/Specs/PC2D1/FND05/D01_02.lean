import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.D01_02

def Expected.lowSimple : Prop :=
  ∃ A : Set ℕ, Enumeration.Simple A ∧ Oracle.turingEquiv (Oracle.jump A) Oracle.K ∧
    ¬ Enumeration.DecidableSet A

end PC2D1.FND05.D01_02
