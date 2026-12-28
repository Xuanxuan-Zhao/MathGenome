import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def completeFilters_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, uncountableInitialOrdinal E k →
  isCofinality E k k →
  ((∀ X F, properPowerFilter E X F → kappaComplete E k X F →
    ∃ U, powerUltrafilter E X U ∧ kappaComplete E k X U ∧ boolSubset E F U) ↔
   (∀ l, isInitial E l → setIncl E k l →
    ∃ P U, fineUltrafilter E k l P U ∧ kappaComplete E k P U))

end Specs.JointFoundations.FND02
