import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SyntaxCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOSub

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes HilbertSyntax
variable {P : List ℕ}

/-- Traverse with the original names on the stack, nearest first. -/
def walk (σ : List ℕ → ℕ → Tm P) (name : List ℕ → ℕ) : Fm P → List ℕ → Fm P
  | .atom r ts, g => .atom r fun i => (ts i).subst (σ g)
  | .equal s t, g => .equal (s.subst (σ g)) (t.subst (σ g))
  | .neg a, g => .neg (walk σ name a g)
  | .imp a b, g => .imp (walk σ name a g) (walk σ name b g)
  | .all i a, g => .all (name g) (walk σ name a (i :: g))

def alpha (P : List ℕ) (a b : ℕ) :=
  validF P a ∧ validF P b ∧ (parse P a).2.Alpha (parse P b).2

def fresh (m : ℕ) (g : List ℕ) := m + g.length

def env (x : ℕ) (r : Tm P) (m : ℕ) (g : List ℕ) (i : ℕ) : Tm P :=
  if i ∈ g then .var (m + (g.length - (g.idxOf i + 1))) else FOL.single x r i

def insertCode (P : List ℕ) (q : ℕ × ℕ) (k : ℕ) :=
  let r := (parse P q.2).1
  let m := max (maximum P q.2) (maximum P k) + 1
  if closed P q.2 then SyntaxCodes.subst P q k else
  if validT P q.2 then
    if validT P k then term ((parse P k).1.subst (FOL.single q.1 r))
    else if validF P k then form (walk (env q.1 r m) (fresh m) (parse P k).2 []) else 0
  else 0

def countT : Tm P → ℕ
  | .var _ => 1
  | .func _ ts => 1 + (List.ofFn fun j => countT (ts j)).sum

def countF : Fm P → ℕ
  | .atom _ ts => 1 + (List.ofFn fun j => countT (ts j)).sum
  | .equal s t => 1 + countT s + countT t
  | .neg a => 1 + countF a
  | .imp a b => 1 + countF a + countF b
  | .all _ a => 1 + countF a

/-- 1 + k + ... + k^c. -/
def geom (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | c+1 => 1 + k * geom k c

namespace Spec
def comparison : Prop := ∀ P, PrimrecRel (alpha P) ∧
  ∀ a b : Fm P, alpha P (form a) (form b) ↔ a.Alpha b
def substitution : Prop := ∀ P, Primrec₂ (insertCode P) ∧
  ∀ x (r : Tm P),
    (∀ t : Tm P, insertCode P (x,term r) (term t) = term (t.subst (FOL.single x r))) ∧
    (∀ a : Fm P, ∃ b : Fm P, insertCode P (x,term r) (form a) = form b ∧ (a.inst x r).Alpha b) ∧
    (r.varFinset = ∅ → ∀ k, insertCode P (x,term r) k = SyntaxCodes.subst P (x,term r) k)
def bound : Prop := Primrec₂ geom ∧ ∀ (P : List ℕ) k, 2 ≤ k → (∀ n ∈ P, n ≤ k) →
  (∀ t : Tm P, 2 * countT t ≤ 2 * geom k (term t)) ∧
  (∀ a : Fm P, 2 * countF a ≤ 2 * geom k (form a))
end Spec
end PC2D1.FND04.ArithCodes
