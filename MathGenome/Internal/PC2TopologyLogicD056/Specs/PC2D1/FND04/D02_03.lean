import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc
import Mathlib.SetTheory.Ordinal.Veblen

namespace PC2D1.FND04.D02_03.Expected
open Arithmetic HilbertSyntax OmegaCalc
open scoped Ordinal
universe u

def modusPonens : Prop := ∀ {P : Option Progression} {r : Nat} {α : Ordinal.{u}}
    {A B : Closed}, rank (.bin false (dual A) B) < r →
    Deriv P r α {.bin false (dual A) B} → Deriv P r α {A} →
    Deriv P r (max ω α + 1 + 1) {B}

def embedding : Prop := ∀ {a : Fm [1]}, HilbertTree PAX a →
    ∃ (r : Nat) (α : Ordinal.{u}), α < ε₀ ∧
      ∀ ρ : Nat → Nat, Deriv none r α {normalize ρ a}

end PC2D1.FND04.D02_03.Expected
