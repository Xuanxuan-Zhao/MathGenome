import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary

open JointFoundations.FND02 JointFoundations.FND02.Core
universe w
namespace Specs.JointFoundations.FND02

/-- FND02-D02-02, forward implication. The compactness formula includes
strong inaccessibility and ranges over internal set-sized signatures. -/
def treeFromCompact_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → satisfies E choiceAx default →
    ∀ {α : Type} (s : α → M) (k : α),
      satisfies E (Inf.weaklyCompact k) s → satisfies E (treeProperty k) s

end Specs.JointFoundations.FND02
