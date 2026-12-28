import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.QEquivalence

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def D01_05 : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y),
    CategoricalEquivalence F ↔
    (∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌, Nonempty (vertex (F.app _ x) ≅ vertex y)) ∧
    ∀ x x' : X _⦋0⦌, WeakHomotopyEquivalence (MapRPost x x' F)

end Specs.JointFoundations.FND08
