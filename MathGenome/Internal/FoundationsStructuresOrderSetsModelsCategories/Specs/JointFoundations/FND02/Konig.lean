import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def isCardinalFamily (I A : M) := graphOn E A I ∧
  ∀ i, E i I → ∃ a, graphValue E A i a ∧ isInitial E a

def isTaggedUnion (I A S : M) := graphOn E A I ∧
  ∀ p, E p S ↔ ∃ i, E i I ∧ ∃ a, graphValue E A i a ∧ ∃ x, E x a ∧ kuratowski E i x p

def isDependentProduct (I B P : M) := graphOn E B I ∧
  ∀ g, E g P ↔ graphOn E g I ∧ ∀ i, E i I →
    ∃ b, graphValue E B i b ∧ ∃ y, E y b ∧ graphValue E g i y
end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def familyRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (i f t : α),
  (satisfies E (cardinalFamily i f) s ↔ isCardinalFamily E (s i) (s f)) ∧
  (satisfies E (taggedUnion i f t) s ↔ isTaggedUnion E (s i) (s f) (s t)) ∧
  (satisfies E (dependentProduct i f t) s ↔ isDependentProduct E (s i) (s f) (s t))

def konig_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ I A B,
  isCardinalFamily E I A → isCardinalFamily E I B →
  (∀ i, E i I → ∀ a b, graphValue E A i a → graphValue E B i b → E a b) →
  ∃ S P, isTaggedUnion E I A S ∧ isDependentProduct E I B P ∧
    injectsInto E S P ∧ (¬ ∃ F, graphOn E F S ∧ isRange E F P) ∧
    (∃ g, E g P) ∧ ((∀ i, ¬ E i I) → (∀ p, ¬ E p S) ∧ ∃! g, E g P) ∧
    ∃ k l, isCardOf E S k ∧ isCardOf E P l ∧ E k l
end Specs.JointFoundations.FND02
