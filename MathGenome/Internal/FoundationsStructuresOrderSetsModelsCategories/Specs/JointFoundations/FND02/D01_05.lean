import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Martin

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def countableMA_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default →
  ∀ o, Omega.leastInductive E o → MAAt E o

def noSuslinTree_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default →
  ∀ h, satisfies E (omegaOne (0 : Fin 1)) ![h] → MAAt E h →
  ∀ t r, ¬ suslinTree E t r

end Specs.JointFoundations.FND02
