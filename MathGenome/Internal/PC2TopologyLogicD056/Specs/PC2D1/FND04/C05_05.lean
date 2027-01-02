import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.StrictFunctor
import Mathlib.Basic.ExistsUnique

namespace PC2D1.FND04.Freeness.Expected
open CategoryTheory Evidence Evidence.Equations SynCCC ChosenCCC
universe u v w

def free : Prop :=
  ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Action Atom) (L : Laws S) (T : Data C) (ρ : Atom → C),
    letI := category S L
    ∃! F : Ty Atom ⥤ C, Strict (chosen S L) T F ∧ ∀ a, F.obj (.atom a) = ρ a

/-- Include the universe of the syntax as well as arbitrary target universes. -/
def complete : Prop :=
  ∀ {Atom : Type u} {Γ : Ctx Atom} {A : Ty Atom} (s t : Tm Γ A),
    ((∀ {C : Type u} [Category.{u} C] (T : Data C) (ρ : Atom → C),
        T.term ρ s = T.term ρ t) ∧
     (∀ {C : Type w} [Category.{v} C] (T : Data C) (ρ : Atom → C),
        T.term ρ s = T.term ρ t)) ↔ Evidence.Equiv s t

end PC2D1.FND04.Freeness.Expected
