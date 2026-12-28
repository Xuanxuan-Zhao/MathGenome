import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EquivalenceSpan

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

/-- Forward direction of D01-05. Essential surjectivity is expressed on
vertices, the objects of the edge category. -/
def EquivalenceNecessary : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y),
    CategoricalEquivalence F →
    (∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌, Nonempty (vertex (F.app _ x) ≅ vertex y)) ∧
    ∀ x x' : X _⦋0⦌, WeakHomotopyEquivalence (MapRPost x x' F)

end Specs.JointFoundations.FND08
