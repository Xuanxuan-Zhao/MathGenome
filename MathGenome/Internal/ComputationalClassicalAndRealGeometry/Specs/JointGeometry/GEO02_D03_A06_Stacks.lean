import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Counters

/-! The stack operations used in the three-counter simulation of GEO02-D03-A06. -/

namespace JointGeometry.CounterMachine.Stack

/-- The symbols are digits in `1, …, b-1`. For an alphabet of size `a < b`,
enumerate its symbols by `Fin a` and use `alphabetDigit`. -/
def Digit (b : Nat) := {d : Nat // 0 < d ∧ d < b}

def alphabetDigit {a b : Nat} (h : a < b) (symbol : Fin a) : Digit b :=
  ⟨symbol.val + 1, Nat.succ_pos _, (Nat.succ_le_of_lt symbol.isLt).trans_lt h⟩

def Digit.toFin {b : Nat} (d : Digit b) : Fin b := ⟨d.val, d.property.2⟩

/-- The head of the list is the least significant digit. -/
def value {b : Nat} : List (Digit b) → Nat
  | [] => 0
  | d :: ds => b * value ds + d.val

/-- Assemble the three counts, preserving the coordinate outside the two registers
used by the fragment. -/
def config {Q : Type} (stack scratch : Fin 3) (other : Fin 3 → Nat)
    (q : Q) (v t : Nat) : Configuration Q :=
  ⟨q, fun k => if k = stack then v else if k = scratch then t else other k⟩

def OtherBounded (stack scratch : Fin 3) (other : Fin 3 → Nat) (cap : Nat) : Prop :=
  ∀ k, k ≠ stack → k ≠ scratch → other k ≤ cap

def KeepsOtherAndBound {Q : Type} (stack scratch : Fin 3) (other : Fin 3 → Nat)
    (cap : Nat) (c : Configuration Q) : Prop :=
  Spec.bounded c cap ∧ ∀ k, k ≠ stack → k ≠ scratch → c.counts k = other k

/-- A finite execution of legal instructions, with the given invariant at
every node, including both endpoints. -/
inductive Trace {Q : Type} [Finite Q] (p : Program Q) (bound : Option Nat)
    (invariant : Configuration Q → Prop) : Configuration Q → Configuration Q → Prop
  | refl {c} : invariant c → Trace p bound invariant c c
  | step {c d e} : invariant c → Spec.step p bound c d →
      Trace p bound invariant d e → Trace p bound invariant c e

def Allows (bound : Option Nat) (cap : Nat) : Prop :=
  ∀ E, bound = some E → cap ≤ E

namespace Spec

def push_correct : Prop :=
  ∀ (b : Nat) (d : Digit b) (stack scratch : Fin 3), stack ≠ scratch →
    ∃ (Q : Type) (_ : Finite Q) (p : Program Q),
      ∀ (xs : List (Digit b)) (s : Nat) (other : Fin 3 → Nat) (bound : Option Nat),
        xs.length ≤ s →
        OtherBounded stack scratch other (b ^ (s + 1)) →
        Allows bound (b ^ (s + 1)) →
        Trace p bound (KeepsOtherAndBound stack scratch other (b ^ (s + 1)))
          (config stack scratch other p.initial (value xs) 0)
          (config stack scratch other p.accepting (value (d :: xs)) 0)

def pop_correct : Prop :=
  ∀ (b : Nat) (hb : 0 < b),
    ∀ (stack scratch : Fin 3), stack ≠ scratch →
      ∃ (Q : Type) (_ : Finite Q) (p : Program Q)
          (exit : Option (Fin b) → Q),
        Function.Injective exit ∧ exit none = p.accepting ∧
        (∀ r, p.instruction (exit r) = none) ∧
        (∀ (xs : List (Digit b)) (s : Nat) (other : Fin 3 → Nat) (bound : Option Nat),
          xs.length ≤ s →
          OtherBounded stack scratch other (b ^ (s + 1)) →
          Allows bound (b ^ (s + 1)) →
          let pop := if value xs = 0 then none else
            some (⟨value xs % b, Nat.mod_lt _ hb⟩ : Fin b)
          pop = xs.head?.map Digit.toFin ∧ value xs / b = value xs.tail ∧
          Trace p bound (KeepsOtherAndBound stack scratch other (b ^ (s + 1)))
            (config stack scratch other p.initial (value xs) 0)
            (config stack scratch other (exit pop) (value xs / b) 0))

end Spec

end JointGeometry.CounterMachine.Stack
