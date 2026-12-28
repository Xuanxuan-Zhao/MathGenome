import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- FND02-D01-01. Both finiteness and countability are internal to the model. -/
def uncountableDeltaSystem_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → satisfies E choiceAx default → ∀ o, Omega.leastInductive E o →
    ∀ A, ¬ injectsInto E A o → (∀ a, E a A → ∃ n, E n o ∧ sameSize E a n) →
    ∃ D r, setIncl E D A ∧ ¬ injectsInto E D o ∧ (∃ n, E n o ∧ sameSize E r n) ∧
      ∀ a b, E a D → E b D → a ≠ b → ∀ x, E x r ↔ E x a ∧ E x b

end Specs.JointFoundations.FND02
