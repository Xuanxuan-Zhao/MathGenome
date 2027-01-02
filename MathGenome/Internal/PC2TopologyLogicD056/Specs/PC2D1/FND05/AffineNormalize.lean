import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.Order.Ring.Int

namespace PC2D1.FND05.Affine

/-- Signed monomials. A true flag negates, index zero denotes the constant one,
and index i+1 denotes parameter i. Repeated indices are added. -/
abbrev Term := List (Bool × ℕ × ℕ)
abbrev Env := ℕ → ℤ

def signed (b : Bool) (v : ℤ) := if b then -v else v

def value (y : Env) (t : Term) : ℤ :=
  (t.map fun p => signed p.1 (p.2.1 * Nat.casesOn p.2.2 (1 : ℤ) y)).sum

/-- Sign and magnitude of the x coefficient, test code and parameter term.
Code zero tests ax+t ≤ 0, positive m tests m ∣ ax+t. -/
abbrev Atom := Bool × ℕ × ℕ × Term

def test (m : ℕ) (v : ℤ) : Prop := if m = 0 then v ≤ 0 else (m : ℤ) ∣ v

def holds (y : Env) (x : ℤ) (a : Atom) : Prop :=
  test a.2.2.1 (signed a.1 (a.2.1 * x) + value y a.2.2.2)

/-- Boolean circuits, output gate first. A true flag selects an atom,
false selects NAND of two gates indexed from zero in the remaining suffix.
Missing wires denote false. NAND alone generates all Boolean operations. -/
abbrev Gate := Bool × Atom × ℕ × ℕ
abbrev Formula := List Gate

def run (y : Env) (x : ℤ) (f : Formula) : List Prop :=
  f.foldr (fun g s => (if g.1 then holds y x g.2.1 else
    ¬ (s.getD g.2.2.1 False ∧ s.getD g.2.2.2 False)) :: s) []

def eval (y : Env) (x : ℤ) (f : Formula) := (run y x f).getD 0 False

/-- Tags 0,1 are lower and upper bounds. Tag 2 is a parameter test
with the same code as an atom. Higher tags are congruences modulo n+1. -/
abbrev Bound := ℕ × ℕ × Term
abbrev DNF := List (List Bound)

def checkBound (y : Env) (z : ℤ) (b : Bound) : Prop :=
  match b.1 with
  | 0 => value y b.2.2 ≤ z
  | 1 => z ≤ value y b.2.2
  | 2 => test b.2.1 (value y b.2.2)
  | _ => ((b.2.1 : ℤ) + 1) ∣ z - value y b.2.2

def sat (y : Env) (z : ℤ) (d : DNF) : Prop :=
  ∃ c ∈ d, ∀ b ∈ c, checkBound y z b

/-- The common scale contributes a mandatory congruence to every clause. -/
def normal (y : Env) (z : ℤ) (p : ℕ × DNF) : Prop :=
  (p.1 : ℤ) ∣ z ∧ sat y z p.2

def Normalization : Prop :=
  ∃ compile : Formula → ℕ × DNF, Primrec compile ∧
    ∀ f, 0 < (compile f).1 ∧ ∀ y,
      (∀ x, eval y x f ↔ normal y ((compile f).1 * x) (compile f)) ∧
      ((∃ x, eval y x f) ↔ ∃ z, normal y z (compile f))

end PC2D1.FND05.Affine
