import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.NegativeArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ClassicalBridge

namespace PC2D1.FND04.C06_06.Expected
open Negative

def comparison : Prop := ∀ (Γ : Set (HA.Form [])) (C : HA.Form []),
  HA.PA Γ C ↔ HA.HA (translate '' Γ) (translate C)

def equiconsistency : Prop := (¬ HA.PA ∅ .bot) ↔ (¬ HA.HA ∅ .bot)

def conservativity : Prop := ∀ (Γ : Set (HA.Form [])) (C : HA.Form []),
  (∀ A ∈ Γ, HA.Negative A) → HA.Negative C → (HA.PA Γ C ↔ HA.HA Γ C)

/-- Includes sentences and universal closures, with free parameters also allowed. -/
def paHilbert : Prop := ∀ A : HA.Form [],
  HA.PA ∅ A ↔ HilbertSyntax.Derives Arithmetic.PA (HilbertSyntax.Formula.expand A)

def paxHilbert : Prop := ∀ A : HA.Form [1],
  HA.PAX ∅ A ↔ HilbertSyntax.Derives Arithmetic.PAX (HilbertSyntax.Formula.expand A)

end PC2D1.FND04.C06_06.Expected
