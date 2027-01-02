import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.QFinite

namespace PC2D1.FND04.LeastGraph
open Arithmetic HilbertSyntax Function

/-- All free coordinates other than y are input parameters. -/
def Single (g : Fm []) (y : Nat) : Prop :=
  ∀ (a : Nat → Nat) (c d : Nat), TrueInNat g (update a y c) →
    TrueInNat g (update a y d) → c = d

def fresh (D : Fm []) (ws : List Nat) (y : Nat) :=
  (insert y (D.fv ∪ ws.toFinset)).sup id + 1

def witnesses (D : Fm []) (ws : List Nat) (t : Nat) : Fm [] :=
  ws.foldr (fun w => boundedEx false w (.var t)) D

def E (D : Fm []) (ws : List Nat) (y t : Nat) : Fm [] :=
  (le (.var y) (.var t)).conj (witnesses D ws t)

/-- The inner v is spelled y, locally shadowing the output. -/
def matrix (D : Fm []) (ws : List Nat) (y t : Nat) : Fm [] :=
  (E D ws y t).conj (boundedAll true (t+1) (.var t)
    (boundedAll false y (.var (t+1)) (E D ws y (t+1)).neg))

def F (D : Fm []) (ws : List Nat) (y : Nat) : Fm [] :=
  let t := fresh D ws y
  .ex t (matrix D ws y t)

def instanceAt (g : Fm []) (y : Nat) (a : Nat → Nat) (c : Nat) : Fm [] :=
  let p := g.subst (update (numeral ∘ a) y (.var y))
  let q : Fm [] := .equal (.var y) (numeral c)
  .all y ((p.imp q).conj (q.imp p))

def Expected.represent : Prop :=
  ∀ (D : Fm []) (ws : List Nat) (y : Nat), Delta0 D → Single (exBlock ws D) y →
    Sigma1 (F D ws y) ∧
    (∀ a, TrueInNat (F D ws y) a ↔ TrueInNat (exBlock ws D) a) ∧
    ∀ a c, TrueInNat (exBlock ws D) (update a y c) →
      Derives (Q []) (instanceAt (F D ws y) y a c)

end PC2D1.FND04.LeastGraph
