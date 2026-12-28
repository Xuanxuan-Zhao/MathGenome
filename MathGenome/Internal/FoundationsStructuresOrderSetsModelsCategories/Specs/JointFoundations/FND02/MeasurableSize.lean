import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def measureUniform_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ k U, uncountableInitialOrdinal E k →
    measureOn E k U → ∀ a, sizeBelow E a k → ¬ ultraPositive E U a

def measurableInaccessible_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ k, measurableCardinal E k →
    satisfies E (stronglyInaccessible ()) (fun _ => k)

end Specs.JointFoundations.FND02
