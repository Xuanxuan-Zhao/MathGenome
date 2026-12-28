import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Primitive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PeanoComparison

namespace JointFoundations.FND01

universe u

/-- Indexed and fixed-carrier recursion, and the unique comparison with a Peano model. -/
theorem indexedRecursionAndPeanoModels :
    Specs.JointFoundations.FND01.indexedRecursionAndPeanoModels.{u} :=
  ⟨indexedPrimitiveRecursion, fixedPrimitiveRecursion,
    peanoComparison, peanoComparisonInverse⟩

end JointFoundations.FND01
