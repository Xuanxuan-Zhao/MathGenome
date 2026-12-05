import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOComplete
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.HardyBMODual
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.JohnNirenberg

namespace Specs.AN06.Hardy

/-- AN06-C06-02. Complex ball BMO is Banach modulo a.e. constants and
represents the continuous dual of atomic H¹ by the integral on finite atom sums.
It satisfies both the quantitative power and exponential oscillation bounds. -/
def bmoAndDuality : Prop :=
  bmoBanach ∧ classOfEqIff ∧ hardyBMODualityType ∧
    johnNirenbergMomentBound ∧ johnNirenbergExponentialBound

end Specs.AN06.Hardy
