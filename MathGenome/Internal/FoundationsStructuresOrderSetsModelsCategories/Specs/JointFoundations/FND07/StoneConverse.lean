import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneData

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
open JointFoundations.FND07.Topology JointFoundations.FND07.Stone
namespace Specs.JointFoundations.FND07

def stoneConverse_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ B z o m j n, isBooleanAlgebra E B z o m j n →
      ∃ X T C e i s c f, isTopology E X T ∧ clopenAlgebra E X T C e i s c ∧
        booleanMap E B z o m j n C e X i s c f ∧
        (∀ a b U, E a B → E b B → graphValue E f a U → graphValue E f b U → a = b) ∧
        (∀ U, E U C → ∃ a, E a B ∧ graphValue E f a U)) →
    booleanPrimeIdealPrinciple E

end Specs.JointFoundations.FND07
