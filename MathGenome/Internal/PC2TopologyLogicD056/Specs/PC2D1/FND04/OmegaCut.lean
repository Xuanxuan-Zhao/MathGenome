import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc

namespace PC2D1.FND04.OmegaCut
open OmegaCalc
open scoped Classical
universe u

/-- The side on which reduction proceeds. Closed terms are normalized numerals. -/
def Oriented : Closed → Prop
  | .eq s a b => ¬ (s = true ↔ a = b)
  | .pred s _ => s = false
  | .bin s _ _ => s = false
  | .quant s _ => s = false

namespace Expected
def orient : Prop := ∀ C : Closed, Oriented C ∨ Oriented (dual C)

def reduceCut : Prop :=
  ∀ {P : Option Progression} {r : Nat} {α β : Ordinal.{u}} {Γ : Sequent}
    {C : Closed}, Oriented C → rank C = r →
    Deriv P r α (insert C Γ) → Deriv P r β (insert (dual C) Γ) →
    Deriv P r (β + α) Γ
end Expected
end PC2D1.FND04.OmegaCut
