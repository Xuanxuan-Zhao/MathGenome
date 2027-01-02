import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine

namespace PC2D1.FND05.D02_13.Expected
open PrefixMachine SequenceTrees

def universalTest : Prop :=
  ∃ G : ℕ → Set Cantor, MartinLofTest G ∧
    ∀ x, Captures G x ↔ ∃ V, MartinLofTest V ∧ Captures V x

end PC2D1.FND05.D02_13.Expected
