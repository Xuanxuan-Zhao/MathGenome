import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMAnalyticTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMKleeneBrouwer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMWellOrder

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMProjection

theorem treesForAnalytic : Expected.treesForAnalytic :=
  RMAnalyticTree.analyticTree

theorem descendingSequenceTest : Expected.descendingSequenceTest := by
  obtain ⟨existsKB, test⟩ := RMKleeneBrouwer.linearization
  refine ⟨closeD existsKB, closeD (fullComplete Set.subset_union_left ?_)⟩
  intro W
  have kb := W.valid test
  have least := W.toWorld.sound RMWellOrder.equivalence
  simp only [W.toWorld.imp, W.toWorld.conj] at kb least ⊢
  intro tree order
  obtain ⟨linear, paths, wf⟩ := kb tree order
  exact ⟨linear, paths, wf, least linear⟩

end PC2D1.FND05.D03
