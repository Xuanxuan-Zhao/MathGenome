import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Konig
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

def konigConsequences_type : Prop := konig_type.{w} ∧
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k o, isInitial E k →
  leastInductive E o → setIncl E o k →
  (∃ μ s l, isCofinality E k μ ∧ isMaps E μ k s ∧ isCardOf E s l ∧ E k l) ∧
  ∃ z u t p c ν, voidSet E z ∧ nextSet E z u ∧ nextSet E u t ∧
    isMaps E k t p ∧ isCardOf E p c ∧ isCofinality E c ν ∧ E k ν

end Specs.JointFoundations.FND02
