import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanPullbacks

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe u

def kanTestOfHomotopyEquivalence : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y), SimplicialHomotopyEquivalence f → KanTest f

def kanTestTwoOfThree : Prop :=
  ∀ {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (KanTest f → KanTest g → KanTest (f ≫ g)) ∧
    (KanTest f → KanTest (f ≫ g) → KanTest g) ∧
    (KanTest g → KanTest (f ≫ g) → KanTest f)

/-- Name the common monic leg q in both spans. -/
def kanTestPushout : Prop :=
  ∀ {P A V W P' A' V' W' : SSet.{u}}
    {l : A ⟶ P} {r : V ⟶ P} {f : W ⟶ A} {q : W ⟶ V}
    {l' : A' ⟶ P'} {r' : V' ⟶ P'} {f' : W' ⟶ A'} {q' : W' ⟶ V'}
    [Mono q] [Mono q'], IsPushout f q l r → IsPushout f' q' l' r' →
    ∀ (a : A ⟶ A') (v : V ⟶ V') (w : W ⟶ W') (p : P ⟶ P'),
    f ≫ a = w ≫ f' → q ≫ v = w ≫ q' → l ≫ p = a ≫ l' → r ≫ p = v ≫ r' →
    KanTest a → KanTest v → KanTest w → KanTest p

def kanTestLift : Prop :=
  ∀ {C D Z B : SSet.{u}} [IsKanComplex Z] [IsKanComplex B]
    (i : C ⟶ D) [Mono i] (p : Z ⟶ B), KanTest i → IsKanFibration p → LiftsAgainst i p

def kanTestDetect : Prop :=
  ∀ {X Y : SSet.{u}} [IsKanComplex X] [IsKanComplex Y]
    (f : X ⟶ Y), KanTest f → SimplicialHomotopyEquivalence f

end Specs.JointFoundations.FND08
