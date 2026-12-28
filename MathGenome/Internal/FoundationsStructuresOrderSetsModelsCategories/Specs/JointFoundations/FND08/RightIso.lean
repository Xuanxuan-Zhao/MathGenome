import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EdgeCategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def EquivalenceLifting {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) : Prop :=
  (∀ T : EdgeTheory.{u}, (T.map p).ReflectsIsomorphisms) ∧
  (∀ (x : X _⦋0⦌) (b : Y _⦋0⦌) (f : Edge (p.app _ x) b), IsIso (edgeClass f) →
    ∃ (y : X _⦋0⦌) (g : Edge x y), p.app _ y = b ∧ (g.map p).edge = f.edge ∧
      IsIso (edgeClass g)) ∧
  (∀ (y : X _⦋0⦌) (a : Y _⦋0⦌) (f : Edge a (p.app _ y)), IsIso (edgeClass f) →
    ∃ (x : X _⦋0⦌) (g : Edge x y), p.app _ x = a ∧ (g.map p).edge = f.edge ∧
      IsIso (edgeClass g))

def RightIso : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsRightFibration p → EquivalenceLifting p

def LeftIso : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsLeftFibration p → EquivalenceLifting p

end Specs.JointFoundations.FND08
