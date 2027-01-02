import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaBasic
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace PC2D1.FND04.OmegaInduction
open OmegaCalc Arithmetic
open scoped Classical Ordinal
universe u

def step (x : Nat) (a : Fm [1]) : Fm [1] :=
  .all x (.imp a (a.inst x (succ (.var x))))

def body (x : Nat) (a : Fm [1]) : Fm [1] :=
  .imp (.conj (a.inst x zero) (step x a)) (.all x a)

noncomputable def context (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) : Sequent :=
  {dual (normalize ρ (a.inst x zero)), dual (normalize ρ (step x a))}

def depth (a : Fm [1]) := rank (normalize (fun _ => 0) a)

namespace Expected
def instances : Prop := ∀ (x : Nat) (a : Fm [1]) (ρ : Nat → Nat) (n : Nat),
  Deriv.{u} none (depth a + 1) ((2 * depth a + 2 + n : Nat) : Ordinal)
    (insert (normalize (Function.update ρ x n) a) (context x a ρ))

def universal : Prop := ∀ (x : Nat) (a : Fm [1]) (ρ : Nat → Nat),
  Deriv.{u} none (depth a + 1) ω
    (insert (normalize ρ (.all x a)) (context x a ρ))

def closures : Prop := ∀ (x : Nat) (a : Fm [1]) (xs : List Nat) (ρ : Nat → Nat),
  Deriv.{u} none (depth a + 1) (ω + 2 + 2 + xs.length)
    {normalize ρ (allBlock xs (body x a))}

def axiomBound : Prop := ∀ (x : Nat) (a : Fm [1]), ∃ k : Nat, ∀ ρ : Nat → Nat,
  Deriv.{u} none (depth a + 1) (ω + k) {normalize ρ (inductionAxiom x a).val}
end Expected
end PC2D1.FND04.OmegaInduction
