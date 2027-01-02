import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMATRtoSep

namespace PC2D1.FND05.D03.Expected

/-- FND05-D03-12. Each extension of RCA₀ derives every instance of
the other scheme, including the universal closure over parameters. -/
def atrIffAnalyticSeparation : Prop :=
  RM.equivalentOver RM.RCA0 RMTrees.arithmeticTransfiniteRecursion
    RMATRtoSep.analyticSeparation

end PC2D1.FND05.D03.Expected
