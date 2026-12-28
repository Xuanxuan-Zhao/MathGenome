import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EdgeCategory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanProduct

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

variable {P A V W : SSet.{u}} [KanComplex A] [KanComplex V] [KanComplex W]

/-- Every arrow below is invertible by EdgeTheory.groupoid. -/
structure KanTriple (f : A ⟶ W) (q : V ⟶ W) where
  a : A _⦋0⦌
  v : V _⦋0⦌
  arrow : vertex (f.app _ a) ⟶ vertex (q.app _ v)

def KanTriple.related (T : EdgeTheory.{u}) {f : A ⟶ W} {q : V ⟶ W}
    (x y : KanTriple f q) : Prop :=
  ∃ (i : vertex x.a ⟶ vertex y.a) (j : vertex x.v ⟶ vertex y.v),
    T.push f i ≫ y.arrow = x.arrow ≫ T.push q j

def pointTriple {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    (h : IsPullback l r f q) (x : P _⦋0⦌) : KanTriple f q :=
  ⟨l.app _ x, r.app _ x, eqToHom (congrArg (vertex (X := W))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) x))⟩

/-- Surjectivity on triple classes and the exact fibers of the point map. -/
def kanPullbackComponents : Prop :=
  ∀ (T : EdgeTheory.{u}) {P A V W : SSet.{u}} [KanComplex A] [KanComplex V]
    [KanComplex W] {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    (h : IsPullback l r f q), IsKanFibration q →
    (∀ t : KanTriple f q, ∃ x, KanTriple.related T (pointTriple h x) t) ∧
    (∀ x y, π₀.mk x = π₀.mk y ↔ KanTriple.related T (pointTriple h x) (pointTriple h y))

def kanPullbackEquivalence : Prop :=
  ∀ {P A V W P' A' V' W' : SSet.{u}} [KanComplex A] [KanComplex V] [KanComplex W]
    [KanComplex A'] [KanComplex V'] [KanComplex W']
    {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    {l' : P' ⟶ A'} {r' : P' ⟶ V'} {f' : A' ⟶ W'} {q' : V' ⟶ W'},
    IsPullback l r f q → IsPullback l' r' f' q' → IsKanFibration q → IsKanFibration q' →
    ∀ (a : A ⟶ A') (v : V ⟶ V') (w : W ⟶ W') (p : P ⟶ P'),
    f ≫ w = a ≫ f' → q ≫ w = v ≫ q' → p ≫ l' = l ≫ a → p ≫ r' = r ≫ v →
    SimplicialHomotopyEquivalence a → SimplicialHomotopyEquivalence v →
    SimplicialHomotopyEquivalence w → SimplicialHomotopyEquivalence p

end Specs.JointFoundations.FND08
