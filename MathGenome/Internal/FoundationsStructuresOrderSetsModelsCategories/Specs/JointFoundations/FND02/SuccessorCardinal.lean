import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def isSuccessorCardinal (k l : M) : Prop :=
  isInitial E k ∧ isInitial E l ∧ E k l ∧
  ∀ t, E t l → ¬ (isInitial E t ∧ E k t)

def isUncountableCardinal (o k : M) : Prop :=
  isInitial E k ∧ ¬ injectsInto E k o

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def successorRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (k l : α),
  (satisfies E (successorCardinal k l) s ↔ isSuccessorCardinal E (s k) (s l)) ∧
  (satisfies E (omegaOne l) s ↔ ∃ o, Omega.leastInductive E o ∧
    isSuccessorCardinal E o (s l)) ∧
  (satisfies E (omegaTwo l) s ↔ ∃ a, (∃ o, Omega.leastInductive E o ∧
    isSuccessorCardinal E o a) ∧ isSuccessorCardinal E a (s l))

def hartogsSuccessor_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ k, isInitial E k → ∃! l, isSuccessorCardinal E k l

def successorBounds_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ k l, isSuccessorCardinal E k l →
    ¬ injectsInto E l k ∧
    (∀ t, isOrdSet E t → ¬ injectsInto E t k → E l t ∨ l = t) ∧
    (∀ t, E t l ↔ isOrdSet E t ∧ injectsInto E t k)

def firstUncountables_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ o, Omega.leastInductive E o →
    isInitial E o ∧ ∃ a b, isSuccessorCardinal E o a ∧ isSuccessorCardinal E a b ∧
      isUncountableCardinal E o a ∧ isUncountableCardinal E o b ∧
      (∀ t, isUncountableCardinal E o t → E a t ∨ a = t) ∧
      (∀ t, isUncountableCardinal E o t → t ≠ a → E b t ∨ b = t)

end Specs.JointFoundations.FND02
