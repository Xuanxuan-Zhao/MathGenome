import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ChoicePrinciples
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def acImpliesDC_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → satisfies E dependentChoiceAx default

def dcImpliesCountableChoice_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E dependentChoiceAx default → satisfies E countableChoiceAx default

end Specs.JointFoundations.FND02
