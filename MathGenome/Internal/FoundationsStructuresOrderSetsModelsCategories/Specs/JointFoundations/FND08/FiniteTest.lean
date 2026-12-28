import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.HornStages

open CategoryTheory
namespace Specs.JointFoundations.FND08
open HornStages
universe u

def changeOfPair : Prop :=
  ∀ {C D C' D' X B : SSet.{u}} [IsKanComplex X] [IsKanComplex B]
    (j : C ⟶ D) [Mono j] (j' : C' ⟶ D') [Mono j']
    (a : C' ⟶ C) (b : D' ⟶ D) (p : X ⟶ B) (s : C ⟶ X) (t : D ⟶ B),
    a ≫ j = j' ≫ b → KanTest a → KanTest b → IsKanFibration p → s ≫ p = j ≫ t →
    (∃ g : D' ⟶ X, j' ≫ g = a ≫ s ∧ g ≫ p = b ≫ t) →
    ∃ g : D ⟶ X, j ≫ g = s ∧ g ≫ p = t

def finiteTest : Prop :=
  ∀ {A B : SSet.{u}} (f : A ⟶ B) [IsKanComplex B] (p : Z f ⟶ B),
    i f ≫ p = f → IsKanFibration p →
    (∀ {C D : SSet.{u}} [C.Finite] [D.Finite] (j : C ⟶ D) [Mono j]
      (s : C ⟶ A) (t : D ⟶ B), s ≫ f = j ≫ t →
      ∃ g : D ⟶ Z f, j ≫ g = s ≫ i f ∧ g ≫ p = t) →
    IsTrivialKanFibration p ∧ SimplicialHomotopyEquivalence p ∧ KanTest f

end Specs.JointFoundations.FND08
