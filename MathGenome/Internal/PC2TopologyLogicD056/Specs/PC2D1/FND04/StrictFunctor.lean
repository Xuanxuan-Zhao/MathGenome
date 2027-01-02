import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SynCCC

namespace PC2D1.FND04.StrictFunctor
open CategoryTheory Evidence Evidence.Equations SynCCC ChosenCCC
universe u v w

def Expected.extension : Prop :=
  ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Action Atom) (L : Laws S) (T : Data C) (ρ : Atom → C),
    letI := category S L
    ∃ F : Ty Atom ⥤ C, Strict (chosen S L) T F ∧
      ∃ h : ∀ A, F.obj A = T.ty ρ A,
        ∀ {A B : Ty Atom} (t : Tm (input A) B),
          F.map (cls t) ≫ eqToHom (h B) =
            eqToHom (h A) ≫ T.pair (T.bang _) (𝟙 (T.ty ρ A)) ≫ T.term ρ t

end PC2D1.FND04.StrictFunctor
