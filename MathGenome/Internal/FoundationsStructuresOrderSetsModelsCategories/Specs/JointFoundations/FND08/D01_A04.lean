import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RelativeMaps

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def boundaryLiftingType : Prop :=
  ∀ {E B : SSet.{u}} [Quasicategory E] [Quasicategory B] (p : E ⟶ B),
    IsInnerFibration p →
    (∀ x y : E _⦋0⦌, WeakHomotopyEquivalence (MapRPost x y p)) →
    (∀ n : ℕ, HasLiftingProperty (BoundaryInclusion (n+1)) p) ∧
    (Function.Surjective (p.app (Opposite.op ⦋0⦌)) → IsTrivialKanFibration p)

end Specs.JointFoundations.FND08
