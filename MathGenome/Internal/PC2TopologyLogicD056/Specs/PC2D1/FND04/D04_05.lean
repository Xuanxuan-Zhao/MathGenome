import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal
import Mathlib.Data.Fintype.BigOperators

namespace PC2D1.FND04.Filtration
open Modal
universe u

abbrev VectorWorld (S : Finset Formula) := ↥S → Bool
abbrev Edges (S : Finset Formula) := VectorWorld S → VectorWorld S → Bool

def label {S : Finset Formula} (x : VectorWorld S) (p : Atom) : Bool :=
  if h : Formula.atom p ∈ S then x ⟨.atom p, h⟩ else false

def evaluate {S : Finset Formula} (r : Edges S) (x : VectorWorld S) : Formula → Bool
  | .atom p => label x p
  | .bot => false
  | .top => true
  | .neg A => !(evaluate r x A)
  | .conj A B => evaluate r x A && evaluate r x B
  | .disj A B => evaluate r x A || evaluate r x B
  | .imp A B => !(evaluate r x A) || evaluate r x B
  | .iff A B => evaluate r x A == evaluate r x B
  | .box A => decide (∀ y, r x y = true → evaluate r y A = true)

def search (A : Formula) : Bool :=
  decide (∃ (r : Edges A.subformulas) (x : VectorWorld A.subformulas), evaluate r x A = true)

def testValid (A : Formula) : Bool := !(search (.neg A))

def Satisfiable (A : Formula) : Prop := ∃ (M : Model.{u}) (w : M.W), M.Sat w A

def Valid (A : Formula) : Prop := ∀ F : Frame.{u}, F.Valid A

namespace Expected

def smallModel : Prop := ∀ A : Formula, Satisfiable.{u} A →
  ∃ (M : Model.{u}) (inst : Fintype M.W) (w : M.W),
    M.Sat w A ∧ @Fintype.card M.W inst ≤ 2 ^ A.subformulas.card

def search_correct : Prop := ∀ A : Formula, search A = true ↔ Satisfiable.{u} A

def testValid_correct : Prop := ∀ A : Formula, testValid A = true ↔ Valid.{u} A

end Expected
end PC2D1.FND04.Filtration
