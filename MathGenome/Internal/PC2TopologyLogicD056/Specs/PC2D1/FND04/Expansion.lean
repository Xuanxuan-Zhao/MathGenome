import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.Expansion
open FirstOrder FOL Sequents
universe u v
variable {L : Language.{u,v}}

def qf : Pure L → Bool
  | .all .. | .ex .. => false
  | .conj A B | .disj A B | .imp A B => qf A && qf B
  | _ => true

def Prenex : Pure L → Prop
  | .all _ A | .ex _ A => Prenex A
  | A => qf A = true

/-- Newest entry first. The indices track every occurrence and the current stock.
The constructors retain the chosen principal and term even for vacuous binders. -/
inductive Ordered (F : Pure L) (initial : Finset Nat) :
    List (Pure L) → Finset Nat → Type (max u v) where
  | start (closed : F.fv = ∅) (pre : Prenex F) : Ordered F initial [F] initial
  | all {l S x A} (previous : Ordered F initial l S)
      (principal : Formula.all x A ∈ l) (b : Nat) (fresh : b ∉ S) :
      Ordered F initial (A.inst x (.var b) :: l) (insert b S)
  | ex {l S x A} (previous : Ordered F initial l S)
      (principal : Formula.ex x A ∈ l) (t : Term L) (available : t.varFinset ⊆ S) :
      Ordered F initial (A.inst x t :: l) S

def completed [DecidableEq (Pure L)] (l : List (Pure L)) : Context L :=
  l.toFinset.filter fun A => qf A = true

namespace Expected
def qfType := ∀ {L : Language.{u,v}}, Pure L → Bool
def PrenexType := ∀ {L : Language.{u,v}}, Pure L → Prop
def OrderedType := ∀ {L : Language.{u,v}}, Pure L → Finset Nat →
  List (Pure L) → Finset Nat → Type (max u v)
def OrderedValue := @Expansion.Ordered
def completedType := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)], List (Pure L) → Context L

def extract : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {F : Pure L},
  F.fv = ∅ → Prenex F → LKFree ∅ {F} →
  ∃ I l S, Nonempty (Ordered F I l S) ∧ Nonempty (LKFree ∅ (completed l))
end Expected
end PC2D1.FND04.Expansion
