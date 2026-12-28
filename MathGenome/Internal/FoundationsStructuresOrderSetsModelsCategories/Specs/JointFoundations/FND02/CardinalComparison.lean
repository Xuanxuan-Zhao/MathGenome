import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Sizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def sameSize (a b : M) := ∃ f, graphOn E f a ∧ isRange E f b ∧
  ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

def isCardOf (a k : M) := isOrdSet E k ∧ sameSize E a k ∧
  ∀ t, E t k → ¬ sameSize E a t

def isInitial (k : M) := isOrdSet E k ∧ ∀ t, E t k → ¬ sameSize E k t
end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def sizeRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a k : α),
  (satisfies E (equipotent a k) s ↔ sameSize E (s a) (s k)) ∧
  (satisfies E (cardinalOf a k) s ↔ isCardOf E (s a) (s k)) ∧
  (satisfies E (initialOrdinal k) s ↔ isInitial E (s k)) ∧
  (satisfies E (infiniteCardinal k) s ↔ isInitial E (s k) ∧
    ∃ o, Omega.leastInductive E o ∧ setIncl E o (s k))

def cardinalExists_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ a, ∃! k, isCardOf E a k ∧ isInitial E k

def cardinalComparison_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ a b k l, isCardOf E a k → isCardOf E b l →
    (injectsInto E a b ↔ E k l ∨ k = l) ∧ (sameSize E a b ↔ k = l)

def infiniteInitialLimit_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ k o, isInitial E k → Omega.leastInductive E o → setIncl E o k →
    OrdinalRec.limitAt E k

def cantorBernstein_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ a b, injectsInto E a b → injectsInto E b a → sameSize E a b

def cantorPower_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ a p, (∀ t, E t p ↔ setIncl E t a) →
    injectsInto E a p ∧ ¬ injectsInto E p a ∧ ¬ ∃ f, graphOn E f a ∧ isRange E f p

end Specs.JointFoundations.FND02
