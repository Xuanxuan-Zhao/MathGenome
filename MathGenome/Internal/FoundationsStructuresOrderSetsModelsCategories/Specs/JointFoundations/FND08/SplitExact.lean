import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ExactStructure

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08

universe v u

def splitExactType : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C],
    IsExactStructure (C := C) (fun ⦃_ _ _⦄ i p => SplitPair i p)

end Specs.JointFoundations.FND08
