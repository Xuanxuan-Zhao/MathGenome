import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealQE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealRing

open FirstOrder FirstOrder.Language JointFoundations.FND03
open JointFoundations.FND03.RingTranslation
universe u
namespace Specs.JointFoundations.FND03

def realClosedFields_type : Prop :=
  (∃ T : expanded.Theory, RealQE.characterizes.{0} T ∧ RealQE.characterizes.{u} T ∧
    EliminatesQuantifiers_value T ∧ Complete T ∧ ModelComplete_value.{0,0,u} T) ∧
  Complete RealRing.common.{u} ∧ ModelComplete_value.{0,0,u} RealRing.common.{u} ∧
    ¬ EliminatesQuantifiers_value RealRing.common.{u}

end Specs.JointFoundations.FND03
