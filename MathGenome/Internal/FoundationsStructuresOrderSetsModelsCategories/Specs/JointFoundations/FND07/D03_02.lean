import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FiniteConstraints

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def primeSeparation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ I F, boolIdeal E B b m j I → boolFilter E B a m F →
    (∀ x, E x I → ¬ E x F) →
  ∀ T l h r s, twoChain E T l h r s →
    ∃ f, boundedLatticeMap E B b a m j T l h r s f ∧
      (∀ x, E x I → graphValue E f x l) ∧
      (∀ x, E x F → graphValue E f x h)

def primeFilterSeparation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ x y, E x B → E y B → ¬ boolLE E m x y →
    ∃ P, primeBoolFilter E B b a m j P ∧ E x P ∧ ¬ E y P

end Specs.JointFoundations.FND07
