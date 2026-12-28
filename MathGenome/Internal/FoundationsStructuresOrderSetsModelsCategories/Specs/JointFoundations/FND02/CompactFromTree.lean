import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def compactFromTree_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (s : α → M) (k : α),
  satisfies E (stronglyInaccessible k) s → satisfies E (treeProperty k) s →
  satisfies E (Inf.weaklyCompact k) s

end Specs.JointFoundations.FND02
