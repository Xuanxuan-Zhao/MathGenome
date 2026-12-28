import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Filters

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def booleanChoicePrinciples_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (booleanPrimeIdealPrinciple E ↔ booleanFilterExtension E) ∧
    (booleanFilterExtension E ↔ powerFilterExtension E) ∧
    (powerFilterExtension E ↔ booleanPrimeIdealPrinciple E) ∧
    (satisfies E choiceAx default →
      booleanPrimeIdealPrinciple E ∧ booleanFilterExtension E ∧ powerFilterExtension E)

end Specs.JointFoundations.FND02
