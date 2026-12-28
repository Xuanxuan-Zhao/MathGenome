import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial

namespace Specs.JointFoundations.FND08
universe u

def singularKanType : Prop :=
  ∀ T : TopCat.{u}, IsKanComplex (Singular.obj T)

end Specs.JointFoundations.FND08
