import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pack
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex

namespace PC2D1.FND04.Cantor
open Pack

/-- Strict comparison of x with y, validity of x, length of x. -/
abbrev Entry := Bool × Bool × ℕ
abbrev Table := List (List Entry)

def lookup (t : Table) (x y : ℕ) : Entry :=
  ((t.getD x []).getD y (false, false, 0))

def step (t : Table) (x y : ℕ) : Entry :=
  (if x = 0 then decide (y ≠ 0) else if y = 0 then false else
     (lookup t (left x) (left y)).1 ||
       (decide (left x = left y) && (lookup t (right x) (right y)).1),
   if x = 0 then true else
     decide (pack (left x) (right x) = x) &&
     (lookup t (left x) 0).2.1 && (lookup t (right x) 0).2.1 &&
     (decide (right x = 0) || decide (left (right x) = left x) ||
       (lookup t (left (right x)) (left x)).1),
   if x = 0 then 0 else (lookup t (right x) 0).2.2 + 1)

def build (n : ℕ) (t : Table) : Table :=
  (List.range (n+1)).map fun x => (List.range (n+1)).map (step t x)

def table : ℕ → Table := Nat.rec (build 0 []) (fun n t => build (n+1) t)

def less (x y : ℕ) := (lookup (table (x+y)) x y).1
def valid (x : ℕ) := (lookup (table x) x 0).2.1
def length (x : ℕ) := (lookup (table x) x 0).2.2
def Term (x : ℕ) : Prop := valid x = true
def Lt (x y : ℕ) : Prop := less x y = true
def Le (x y : ℕ) : Prop := x = y ∨ Lt x y
def Sorted (xs : List ℕ) : Prop :=
  (∀ x ∈ xs, Term x) ∧ xs.IsChain (fun a b => Le b a)

namespace Spec

def effective : Prop := Primrec table ∧ Primrec valid ∧ Primrec length ∧ Primrec₂ less
def stable : Prop := ∀ n x y, x ≤ n → y ≤ n →
  lookup (table n) x y = (less x y, valid x, length x)
def zero : Prop := Term 0 ∧ length 0 = 0
def cell : Prop := ∀ a t, Term (pack a t) ↔
  Term a ∧ Term t ∧ (t = 0 ∨ Le (left t) a)
def reject : Prop := ∀ x, x ≠ 0 → (∀ a t, pack a t ≠ x) → ¬ Term x
def terms : Prop := ∀ x, Term x ↔ ∃ xs, payload xs = x ∧ Sorted xs
def size : Prop := ∀ xs, length (payload xs) = xs.length
def lex : Prop := ∀ xs ys, Lt (payload xs) (payload ys) ↔ List.Lex Lt xs ys

end Spec
end PC2D1.FND04.Cantor
