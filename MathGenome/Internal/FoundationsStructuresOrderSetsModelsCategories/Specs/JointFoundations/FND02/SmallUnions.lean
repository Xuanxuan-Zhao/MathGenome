import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def smallUnions_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  Omega.leastInductive E o → setIncl E o k → isCofinality E k k →
  ∀ i f, graphOn E f i → (∃ l, isCardOf E i l ∧ E l k) →
  (∀ j a, graphValue E f j a → ∃ l, isCardOf E a l ∧ E l k) →
  (∃ s, (∀ p, E p s ↔ ∃ j a x, graphValue E f j a ∧ E x a ∧ kuratowski E j x p) ∧
    ∃ l, isCardOf E s l ∧ E l k) ∧
  ∃ u, (∀ x, E x u ↔ ∃ j a, graphValue E f j a ∧ E x a) ∧
    ∃ l, isCardOf E u l ∧ E l k

def shortSequenceBound_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  Omega.leastInductive E o → setIncl E o k → isCofinality E k k →
  ∀ i f, E i k → graphOn E f i → (∀ j a, graphValue E f j a → E a k) →
  ∃ b, E b k ∧ ∀ j a, graphValue E f j a → E a b

end Specs.JointFoundations.FND02
