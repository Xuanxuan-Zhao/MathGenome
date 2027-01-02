import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HA
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hilbert
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck

namespace PC2D1.FND04.ClassicalBridge.Expected
open Arithmetic HilbertSyntax

/-- Free variables may also be left as parameters. In particular this
applies to every sentence and to HA.universalClosure of any formula. -/
def pa : Prop := ∀ A : HA.Form [],
  HA.PA ∅ A ↔ Derives Arithmetic.PA (Formula.expand A)

def pax : Prop := ∀ A : HA.Form [1],
  HA.PAX ∅ A ↔ Derives Arithmetic.PAX (Formula.expand A)

def certificates : Prop := ∀ P scope (a : Fm P),
  Derives (peano P scope) a ↔
    ∃ p, ProofCheck.Tree P ⟨true, some scope⟩ (fun _ _ => 0) p a

end PC2D1.FND04.ClassicalBridge.Expected
