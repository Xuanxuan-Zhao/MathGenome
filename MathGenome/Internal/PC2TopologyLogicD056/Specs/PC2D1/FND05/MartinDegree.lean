import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_05

namespace PC2D1.FND05.MartinDegree.Expected

def totalityDegree : Prop :=
  Oracle.turingEquiv C03_05.TOT (Oracle.iterJump ∅ 2)

end PC2D1.FND05.MartinDegree.Expected
