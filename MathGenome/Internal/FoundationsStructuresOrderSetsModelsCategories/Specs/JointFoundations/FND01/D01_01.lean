import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Primitive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PeanoComparison

namespace Specs.JointFoundations.FND01

universe u

/-- FND01-D01-01, including preservation of the constructors by the inverse. -/
def indexedRecursionAndPeanoModels : Prop :=
  indexedPrimitiveRecursion.{u} ∧ fixedPrimitiveRecursion.{u} ∧
  peanoComparison.{u} ∧ peanoComparisonInverse.{u}

end Specs.JointFoundations.FND01
