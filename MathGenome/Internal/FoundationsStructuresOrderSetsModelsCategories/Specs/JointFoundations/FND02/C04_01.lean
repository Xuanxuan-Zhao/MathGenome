import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HartogsChoice

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def zornChoice_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E zornAx default → satisfies E choiceAx default

def choiceEquivalences_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (satisfies E choiceAx default ↔ satisfies E wellOrderingAx default) ∧
    (satisfies E wellOrderingAx default ↔ satisfies E zornAx default) ∧
    (satisfies E zornAx default ↔ satisfies E choiceAx default)

end Specs.JointFoundations.FND02
