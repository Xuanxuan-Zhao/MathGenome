import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def strongToWeak_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (k : α),
  satisfies E (stronglyInaccessible k) v → satisfies E (weaklyInaccessible k) v

def rankSizes_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (k : α),
  satisfies E (stronglyInaccessible k) v →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) →
  (∀ a A, E a (v k) → instanceRel E q u a A → ∃ l, isCardOf E A l ∧ E l (v k)) ∧
  ∀ K, instanceRel E q u (v k) K →
    (∀ x, E x K → ∃ l, isCardOf E x l ∧ E l (v k)) ∧ isCardOf E K (v k)

end Specs.JointFoundations.FND02
