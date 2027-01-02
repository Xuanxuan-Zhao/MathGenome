import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoSort

namespace PC2D1.FND04.D02_06
open Arithmetic

def changeTerm {P Q : List Nat} : Tm P → Tm Q
  | .var i => .var i
  | .func f v => .func f fun i => changeTerm (v i)

def firstArg {n : Nat} (r : Letter [1] n) : Fin n :=
  ⟨0, by rw [← r.property]; have h : r.val = 0 := Fin.eq_zero (r.val : Fin 1); rw [h]; decide⟩

def member (u : Nat) : Fm [1] → TwoSort.Formula
  | .atom r ts => .mem (changeTerm (ts (firstArg r))) u
  | .equal s t => .equal (changeTerm s) (changeTerm t)
  | .neg a => .neg (member u a)
  | .imp a b => .imp (member u a) (member u b)
  | .all x a => .all x (member u a)

/-- On the arithmetical fragment all set names refer to the sole parameter.
The last clause is unreachable there. -/
def asPredicate : TwoSort.Formula → Fm [1]
  | .equal s t => .equal (changeTerm s) (changeTerm t)
  | .mem t _ => X (changeTerm t)
  | .setEq _ _ =>
    let p := X (.var 0)
    .all 0 ((p.imp p).conj (p.imp p))
  | .neg a => .neg (asPredicate a)
  | .imp a b => .imp (asPredicate a) (asPredicate b)
  | .all x a => .all x (asPredicate a)
  | .allSet .. => .falsum

def Expected.parameter : Prop :=
  ∀ (u : Nat) (a : TwoSort.Formula), a.IsArithmetic → a.fv = ∅ → a.fs ⊆ {u} →
    (TwoSort.Derives TwoSort.ACA (.allSet u a) ↔ HilbertSyntax.Derives PAX (asPredicate a))

def Expected.sentence : Prop :=
  ∀ (u : Nat) (s : HilbertSyntax.Sentence (lang [1])),
    TwoSort.Derives TwoSort.ACA (.allSet u (member u s.val)) ↔ HilbertSyntax.Proves PAX s
end PC2D1.FND04.D02_06
