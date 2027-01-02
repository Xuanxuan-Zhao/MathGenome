import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RM
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ACA

namespace PC2D1.FND05.RMAcaBridge.Expected
open PC2D1.FND04 TwoSort RM

/-- D03 uses the permitted Robinson presentation with defined order. -/
def arithmeticBase : Prop := provesScheme ACA Q
def baseFromACA : Prop := provesScheme ACA RCA0
def d03FromACA : Prop := provesScheme ACA ACA0
def acaFromD03 : Prop := provesScheme ACA0 ACA
def derivability : Prop := ∀ a : Formula, Derives ACA0 a ↔ Derives ACA a
def arithmeticInduction : Prop := ∀ (x : Nat) (a : Formula), a.IsArithmetic →
  Proves ACA0 (inductionInstance x a)

end PC2D1.FND05.RMAcaBridge.Expected
