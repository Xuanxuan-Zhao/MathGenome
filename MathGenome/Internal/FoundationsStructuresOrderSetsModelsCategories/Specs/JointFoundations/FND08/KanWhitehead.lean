import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanPullbacks

open CategoryTheory SSet
namespace Specs.JointFoundations.FND08
universe u

def kanWeakBoundary : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsKanComplex X → IsKanComplex Y →
    IsKanFibration p → WeakHomotopyEquivalence p → IsTrivialKanFibration p

def kanWhitehead : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y), IsKanComplex X → IsKanComplex Y →
    WeakHomotopyEquivalence f → SimplicialHomotopyEquivalence f

def kanPullbackWeak : Prop :=
  ∀ {P A V W P' A' V' W' : SSet.{u}} [KanComplex A] [KanComplex V] [KanComplex W]
    [KanComplex A'] [KanComplex V'] [KanComplex W']
    {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    {l' : P' ⟶ A'} {r' : P' ⟶ V'} {f' : A' ⟶ W'} {q' : V' ⟶ W'},
    IsPullback l r f q → IsPullback l' r' f' q' → IsKanFibration q → IsKanFibration q' →
    ∀ (a : A ⟶ A') (v : V ⟶ V') (w : W ⟶ W') (p : P ⟶ P'),
    f ≫ w = a ≫ f' → q ≫ w = v ≫ q' → p ≫ l' = l ≫ a → p ≫ r' = r ≫ v →
    WeakHomotopyEquivalence a → WeakHomotopyEquivalence v →
    WeakHomotopyEquivalence w →
    SimplicialHomotopyEquivalence p ∧ WeakHomotopyEquivalence p

end Specs.JointFoundations.FND08
