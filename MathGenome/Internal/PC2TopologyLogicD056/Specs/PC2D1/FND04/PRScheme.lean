import Mathlib.Data.Fin.Tuple.Basic

namespace PC2D1.FND04

/-- Finite trees for the primitive recursive functions of FND04 and FND05.
The children of a composition are indexed in the order of the outer inputs. -/
inductive PRScheme : Nat → Type where
  | zero {n : Nat} : PRScheme n
  | succ : PRScheme 1
  | proj {n : Nat} (i : Fin n) : PRScheme n
  | comp {n m : Nat} (outer : PRScheme m) (args : Fin m → PRScheme n) : PRScheme n
  | prec {n : Nat} (base : PRScheme n) (step : PRScheme (n + 2)) : PRScheme (n + 1)

namespace PRScheme

/-- External interpretation on tuples of natural numbers. The final input of
a recursion is the counter. The step receives parameters, index, then value. -/
def eval : {n : Nat} → PRScheme n → (Fin n → Nat) → Nat
  | _, .zero, _ => 0
  | _, .succ, x => (x 0).succ
  | _, .proj i, x => x i
  | _, .comp f gs, x => eval f (fun i => eval (gs i) x)
  | n + 1, .prec g h, x =>
    Nat.recAux (motive := fun _ => Nat) (eval g (Fin.init x))
      (fun j v => eval h (Fin.snoc (Fin.snoc (Fin.init x) j) v)) (x (Fin.last n))

end PRScheme

namespace Expected
open PRScheme

def EvalType := ∀ {n : Nat}, PRScheme n → (Fin n → Nat) → Nat

def zero_eq : Prop := ∀ {n : Nat} (x : Fin n → Nat), eval zero x = 0
def succ_eq : Prop := ∀ x : Fin 1 → Nat, eval succ x = x 0 + 1
def proj_eq : Prop := ∀ {n : Nat} (i : Fin n) (x : Fin n → Nat), eval (proj i) x = x i
def comp_eq : Prop := ∀ {n m : Nat} (f : PRScheme m) (gs : Fin m → PRScheme n)
  (x : Fin n → Nat), eval (comp f gs) x = eval f (fun i => eval (gs i) x)
def prec_zero : Prop := ∀ {n : Nat} (g : PRScheme n) (h : PRScheme (n + 2))
  (x : Fin n → Nat), eval (prec g h) (Fin.snoc x 0) = eval g x
def prec_succ : Prop := ∀ {n : Nat} (g : PRScheme n) (h : PRScheme (n + 2))
  (x : Fin n → Nat) (j : Nat), eval (prec g h) (Fin.snoc x (j + 1)) =
    eval h (Fin.snoc (Fin.snoc x j) (eval (prec g h) (Fin.snoc x j)))

end Expected
end PC2D1.FND04
