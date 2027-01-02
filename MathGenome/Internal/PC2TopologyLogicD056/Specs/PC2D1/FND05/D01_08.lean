import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.D01_08
open Oracle

def Expected.sacksJumpInversion : Prop :=
  ∀ J : Set ℕ, enumerable J K → turingLE K J →
    ∃ A : Set ℕ, Enumeration.CE A ∧ turingEquiv (jump A) J

end PC2D1.FND05.D01_08
