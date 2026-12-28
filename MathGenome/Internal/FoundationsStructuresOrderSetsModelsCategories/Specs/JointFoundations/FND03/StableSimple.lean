import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder
universe u v
namespace Specs.JointFoundations.FND03

def stableSimple_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, Stable_value T → SimpleTheory_value T

end Specs.JointFoundations.FND03
