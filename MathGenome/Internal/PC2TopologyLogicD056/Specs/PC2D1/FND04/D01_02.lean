import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Realizability

namespace PC2D1.FND04.Realizability.D01_02Expected
open Arithmetic

def replacement : Prop :=
  ∀ (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : HA.Form []) (x : Nat) (s t : Tm []),
    value ρ s = value ρ t →
    (realizes p ρ e (B.inst x s) ↔ realizes p ρ e (B.inst x t))

def substitution : Prop :=
  ∀ (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : HA.Form []) (x : Nat) (t : Tm []),
    realizes p ρ e (B.inst x t) ↔ realizes p (Function.update ρ x (value ρ t)) e B

def simultaneous : Prop :=
  ∀ (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : HA.Form []) (σ : Nat → Tm []),
    realizes p ρ e (B.subst σ) ↔ realizes p (fun x => value ρ (σ x)) e B

end PC2D1.FND04.Realizability.D01_02Expected
