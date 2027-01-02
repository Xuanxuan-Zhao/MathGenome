import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Pruning
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.IntervalClosedChoice

namespace PC2D1.FND05.D02_09
open Weihrauch CompactExamples RationalCodes Pruning
attribute [local instance] PiNat.metricSpace

/-- All three pairwise equivalences for ordinary Weihrauch reducibility. -/
def equivalenceSpec : Prop :=
  Equivalent (closedChoice point) pathChoice ∧
  Equivalent (closedChoice point) (closedChoice unitCenter) ∧
  Equivalent pathChoice (closedChoice unitCenter)

end PC2D1.FND05.D02_09
