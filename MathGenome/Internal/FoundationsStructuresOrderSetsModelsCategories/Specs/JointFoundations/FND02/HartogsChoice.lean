import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ChoicePrinciples
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Graphs

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def choiceWellOrdering_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → satisfies E wellOrderingAx default

def wellOrderingZorn_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E wellOrderingAx default → satisfies E zornAx default

end Specs.JointFoundations.FND02
