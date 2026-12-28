import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BooleanData

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def primeComplements_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
    (∀ F, primeBoolFilter E B b a m j F →
      ∃! I, primeBoolIdeal E B b a m j I ∧ ∀ x, E x I ↔ E x B ∧ ¬ E x F) ∧
    (∀ I, primeBoolIdeal E B b a m j I →
      ∃! F, primeBoolFilter E B b a m j F ∧ ∀ x, E x I ↔ E x B ∧ ¬ E x F)

def primeCharacters_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ T l h r s, twoChain E T l h r s →
    (∀ F, primeBoolFilter E B b a m j F →
      ∃! f, boundedLatticeMap E B b a m j T l h r s f ∧ membershipTruthMap E B F l h f) ∧
    (∀ f, boundedLatticeMap E B b a m j T l h r s f →
      ∃! F, primeBoolFilter E B b a m j F ∧ membershipTruthMap E B F l h f ∧
        ∀ x, E x F ↔ E x B ∧ graphValue E f x h)

def trivialNoPoints_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j → b = a →
    (¬ ∃ F, primeBoolFilter E B b a m j F) ∧
    (¬ ∃ I, primeBoolIdeal E B b a m j I) ∧
    ∀ T l h r s, twoChain E T l h r s →
      ¬ ∃ f, boundedLatticeMap E B b a m j T l h r s f

end Specs.JointFoundations.FND07
