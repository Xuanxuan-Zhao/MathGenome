import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Pruning
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.IntervalClosedChoice

namespace PC2D1.FND05.D02_09

theorem equivalence : equivalenceSpec := by
  obtain ⟨toTree, fromTree⟩ := Pruning.equivalence
  obtain ⟨fromInterval, toInterval⟩ := IntervalClosedChoice.equivalenceTheorem
  exact ⟨⟨toTree, fromTree⟩, ⟨toInterval, fromInterval⟩,
    Weihrauch.trans fromTree toInterval, Weihrauch.trans fromInterval toTree⟩

end PC2D1.FND05.D02_09
