import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMIncreasing

namespace PC2D1.FND05.D03.Expected
open PC2D1.FND04 TwoSort RM

def monotoneSequences : Prop :=
  equivalentOver RCA0 arithmeticComprehension {RMIncreasing.principle}

end PC2D1.FND05.D03.Expected
