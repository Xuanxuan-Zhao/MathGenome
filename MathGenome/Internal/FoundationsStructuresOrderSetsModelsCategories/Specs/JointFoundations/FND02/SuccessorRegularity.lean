import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def successorRegularity_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k l o, isSuccessorCardinal E k l →
    Omega.leastInductive E o → setIncl E o k → setIncl E o l ∧ isCofinality E l l

def regularAbove_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ a, isOrdSet E a →
    ∃ l, E a l ∧ isInitial E l ∧ (∃ o, Omega.leastInductive E o ∧ setIncl E o l) ∧
      isCofinality E l l

def firstRegularSuccessors_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ o, Omega.leastInductive E o →
    ∃ a b, isSuccessorCardinal E o a ∧ isSuccessorCardinal E a b ∧
      setIncl E o a ∧ isCofinality E a a ∧ setIncl E o b ∧ isCofinality E b b

end Specs.JointFoundations.FND02
