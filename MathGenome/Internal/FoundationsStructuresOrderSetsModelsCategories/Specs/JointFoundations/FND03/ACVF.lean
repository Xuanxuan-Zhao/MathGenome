import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.QE

open FirstOrder FirstOrder.Language JointFoundations.FND03.ValuedSyntax
namespace Specs.JointFoundations.FND03

def acvfQE_type : Prop :=
  ∃ T : divLanguage.Theory, EliminatesQuantifiers_value T ∧
    ∀ (F : Type) [Nonempty F] [S : divLanguage.Structure F],
      F ⊨ T ↔ ∃ (_ : Field F) (A : ValuationSubring F), S = divStructure A ∧
        IsAlgClosed F ∧ ∃ x : F, x ∉ A

end Specs.JointFoundations.FND03
