import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ZeroToInterval
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.IntervalToZero
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniqueZero

namespace PC2D1.FND05.D02_07
open MetricNames RationalCodes Weihrauch
universe u

/-- Only continuity relative to promised input names is required. -/
def hasSelector (P : Problem) : Prop :=
  ∃ S : Name → Name, ContinuousOn S P.dom ∧ ∀ p ∈ P.dom, P.solves p (S p)

def statement : Prop :=
  Equivalent ZeroToInterval.zeros (intervalChoice unitCenter) ∧
  ¬ hasSelector ZeroToInterval.zeros ∧
  ¬ hasSelector (intervalChoice unitCenter) ∧
  ZeroToInterval.instanceSpec ∧ UniqueZero.uniformSpec.{u}

end PC2D1.FND05.D02_07
