import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest

namespace Specs.JointFoundations.FND08
universe u

def unitKanTestType : Prop :=
  ∀ P : SSet.{u}, KanTest (sSetTopAdj.unit.app P)

def kanUnitType : Prop :=
  ∀ P : SSet.{u}, IsKanComplex P → SimplicialHomotopyEquivalence (sSetTopAdj.unit.app P)

end Specs.JointFoundations.FND08
