import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.QE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MC

universe u v w
namespace JointFoundations.FND03

/-- Quantifier elimination and model completeness tests, FND03-C04-01. -/
theorem eliminationTests : Specs.JointFoundations.FND03.eliminationTests_type.{u,v,w} :=
  ⟨@qeOfTypes.{u,v}, @qeOfLiterals.{u,v}, @modelComplete_iff_reflectsExistentials.{u,v,w}⟩

end JointFoundations.FND03
