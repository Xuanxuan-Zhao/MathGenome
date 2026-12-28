import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

/-- The complex of prisms with both endpoint rows constant is Kan. -/
def wideKanType : Prop :=
  ∀ {X : SSet.{u}} [Quasicategory X] (a b : X _⦋0⦌), KanComplex (WideMap a b)

end Specs.JointFoundations.FND08
