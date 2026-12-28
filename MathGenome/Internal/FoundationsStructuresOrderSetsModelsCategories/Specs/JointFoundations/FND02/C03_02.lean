import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

def infiniteSquare_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  leastInductive E o → setIncl E o k → ∃ p, isProduct E k k p ∧ isCardOf E p k

def infiniteArithmetic_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o l, isInitial E k →
  leastInductive E o → setIncl E o k → isInitial E l → setIncl E l k →
  (∃ z u s, voidSet E z ∧ nextSet E z u ∧
    (∀ p, E p s ↔ (∃ x, E x l ∧ kuratowski E z x p) ∨
      (∃ x, E x k ∧ kuratowski E u x p)) ∧ isCardOf E s k) ∧
  ∃ p, isProduct E l k p ∧ (voidSet E l → isCardOf E p l) ∧
    (¬ voidSet E l → isCardOf E p k)

def boundedUnion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  leastInductive E o → setIncl E o k → ∀ i f, graphOn E f i → injectsInto E i k →
  (∀ j a, graphValue E f j a → injectsInto E a k) →
  ∃ u, (∀ x, E x u ↔ ∃ j a, graphValue E f j a ∧ E x a) ∧ injectsInto E u k

def finitePowers_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  leastInductive E o → setIncl E o k → ∀ a, injectsInto E a k →
  (∀ n, E n o → ∃ p, (∀ f, E f p ↔ finiteSeq E a n f) ∧ injectsInto E p k ∧
    (sameSize E a k → ¬ voidSet E n → isCardOf E p k)) ∧
  ∃ s, (∀ f, E f s ↔ ∃ n, E n o ∧ finiteSeq E a n f) ∧ injectsInto E s k ∧
    (sameSize E a k → isCardOf E s k)

end Specs.JointFoundations.FND02
