import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PABase

namespace PC2D1.FND04.PACollect
open Arithmetic HilbertSyntax PABase

def boundedBlock (b : Nat) (xs : List Nat) (a : F) : F :=
  xs.foldr (fun x d => boundedEx false x (v b) d) a

def equivalent (a d : F) : F := (a.imp d).conj (d.imp a)

def normal (a : F) : Prop :=
  ∃ d : F, Sigma1 d ∧ d.fv ⊆ a.fv ∧ Proves PA (close (equivalent a d))

/-- Substitution of a graph value for the slot x, by a bounded read. -/
def readGraph (x : Nat) (t : T) (g a : F) : F :=
  boundedEx false x t (g.conj a)

inductive Positive : F → Prop where
  | bounded {a} : Delta0 a → Positive a
  | conj {a d} : Positive a → Positive d → Positive (a.conj d)
  | ex (x : Nat) {a} : Positive a → Positive (.ex x a)
  | all (strict : Bool) (i : Nat) (t : T) {a} :
      i ∉ t.varFinset → Positive a → Positive (boundedAll strict i t a)

def finiteAnd : List F → F
  | [] => .equal zero zero
  | a :: as => a.conj (finiteAnd as)

namespace Expected
def collection : Prop :=
  ∀ (i b : Nat) (n : T) (xs : List Nat) (a : F),
    i ∉ n.varFinset → b ≠ i → b ∉ n.varFinset → b ∉ xs → b ∉ a.fv →
    let lhs := boundedAll true i n (exBlock xs a)
    let rhs := Formula.ex b (boundedAll true i n (boundedBlock b xs a))
    Proves PA (close (equivalent lhs rhs)) ∧ (Delta0 a → Sigma1 rhs)

def normalize : Prop := ∀ a, Positive a → normal a

def finite : Prop := ∀ as, (∀ a ∈ as, Sigma1 a) → normal (finiteAnd as)

def graph : Prop :=
  ∀ (x y : Nat) (t : T) (g a : F), x ∉ t.varFinset → y ≠ x → y ∉ g.fv →
    Delta0 g → Sigma1 a →
    normal (readGraph x t g a) ∧ (Delta0 a → Delta0 (readGraph x t g a)) ∧
    Proves PA (close (((Arithmetic.le (v x) t).conj
      (g.conj (.all y ((g.inst x (v y)).imp (.equal (v y) (v x)))))).imp
        (equivalent (readGraph x t g a) a)))
end Expected
end PC2D1.FND04.PACollect
