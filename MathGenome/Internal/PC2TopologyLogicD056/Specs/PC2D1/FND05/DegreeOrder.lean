import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01
import Mathlib.Order.Lattice

namespace PC2D1.FND05.Oracle

/-- Degrees of sets under mutual oracle computability. -/
def SetDegree := Quot turingEquiv

def degree (A : Set ℕ) : SetDegree := Quot.mk turingEquiv A

namespace DegreeSpec

def preorder : Prop :=
  (∀ A, turingLE A A) ∧
  (∀ {A B C}, turingLE A B → turingLE B C → turingLE A C)

def joinProperty : Prop :=
  (∀ A B, turingLE A (join A B) ∧ turingLE B (join A B)) ∧
  (∀ A B C, turingLE (join A B) C ↔ turingLE A C ∧ turingLE B C)

def congruence : Prop :=
  ∀ {A A' B B'}, turingEquiv A A' → turingEquiv B B' →
    (turingLE A B ↔ turingLE A' B') ∧ turingEquiv (join A B) (join A' B')

def semilattice : Prop :=
  ∃ s : SemilatticeSup SetDegree,
    letI := s
    (∀ A B, degree A ≤ degree B ↔ turingLE A B) ∧
    (∀ A B, degree A = degree B ↔ turingEquiv A B) ∧
    (∀ A B, degree A ⊔ degree B = degree (join A B))

end DegreeSpec
end PC2D1.FND05.Oracle
