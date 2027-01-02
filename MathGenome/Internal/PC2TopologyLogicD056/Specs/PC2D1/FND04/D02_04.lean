import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc
import Mathlib.SetTheory.Ordinal.Veblen

namespace PC2D1.FND04.D02_04.Expected
open OmegaCalc Ordinal
universe u

def lowerRank : Prop :=
  ∀ {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ : Sequent},
    Deriv P (r + 1) α Γ → Deriv P r (ω ^ α) Γ

def eliminate : Prop :=
  ∀ {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ : Sequent},
    Deriv P r α Γ → Deriv P 0 ((fun a : Ordinal.{u} => ω ^ a)^[r] α) Γ

def bound_lt_epsilon : Prop :=
  ∀ (r : Nat) {α : Ordinal.{u}}, α < ε₀ →
    (fun a : Ordinal.{u} => ω ^ a)^[r] α < ε₀

end PC2D1.FND04.D02_04.Expected
