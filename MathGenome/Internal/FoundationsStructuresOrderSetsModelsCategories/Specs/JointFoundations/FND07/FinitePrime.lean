import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.InternalPrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core

namespace Specs.JointFoundations.FND07

/-- Finiteness is witnessed by an internal enumeration, possibly with repetitions. -/
def finitePrime_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
    (∃ o n e, leastInductive E o ∧ E n o ∧ finiteSeq E B n e ∧
      ∀ x, E x B → ∃ i, E i n ∧ graphValue E e i x) →
  ∀ I F, boolIdeal E B b m j I → boolFilter E B a m F →
    (∀ x, E x I → ¬ E x F) →
  ∀ T l h r s, twoChain E T l h r s →
    ∃ f, boundedLatticeMap E B b a m j T l h r s f ∧
      (∀ x, E x I → graphValue E f x l) ∧
      (∀ x, E x F → graphValue E f x h)

end Specs.JointFoundations.FND07
