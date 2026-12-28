import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.QE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MC

universe u v w
namespace Specs.JointFoundations.FND03

/-- FND03-C04-01. The first two implications compare tuples across models.
The equivalence tests reflection along embeddings for arbitrary finite blocks. -/
def eliminationTests_type : Prop :=
  qeOfTypes_type.{u,v} ∧ qeOfLiterals_type.{u,v} ∧
    modelComplete_iff_reflectsExistentials_type.{u,v,w}

end Specs.JointFoundations.FND03
