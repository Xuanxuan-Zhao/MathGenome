import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01

namespace PC2D1.FND05.C03_08.Expected
open SequenceTrees BinaryTrees Oracle

def perfectAntichain : Prop :=
  ∃ P : Set Cantor, P.Nonempty ∧ Perfect P ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      ¬ turingLE (asSet a) (asSet b) ∧ ¬ turingLE (asSet b) (asSet a)

end PC2D1.FND05.C03_08.Expected
