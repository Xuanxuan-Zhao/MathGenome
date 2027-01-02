import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMATRtoSep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSepToATR

namespace PC2D1.FND05.D03

theorem atrIffAnalyticSeparation : Expected.atrIffAnalyticSeparation := by
  refine ⟨RMATRtoSep.separationFromATR, ?_⟩
  -- Both directions use definitionally identical closed separation instances.
  change RM.provesScheme (RM.RCA0 ∪ RMSepToATR.analyticSeparation)
    RMTrees.arithmeticTransfiniteRecursion
  exact RMSepToATR.recursion

end PC2D1.FND05.D03
