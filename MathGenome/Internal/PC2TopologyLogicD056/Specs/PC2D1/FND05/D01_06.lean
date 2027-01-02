import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.D01_06.Expected
open Enumeration Oracle

def minimalPair : Prop :=
  ∃ A B : Set ℕ, CE A ∧ CE B ∧ ¬ DecidableSet A ∧ ¬ DecidableSet B ∧
    ∀ X : Set ℕ, turingLE X A → turingLE X B → DecidableSet X

end PC2D1.FND05.D01_06.Expected
