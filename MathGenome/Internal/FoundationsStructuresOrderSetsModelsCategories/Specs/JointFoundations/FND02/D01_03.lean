import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubCofinality

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- FND02-D01-03. The three slots are ω₂, ω₁ and the cofinality class. -/
def stationaryNonreflection_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → satisfies E choiceAx default →
    ∃ k m s, satisfies E (omegaTwo (0 : Fin 3)) ![k,m,s] ∧
      satisfies E (omegaOne (1 : Fin 3)) ![k,m,s] ∧
      satisfies E (cofinalitySet (0 : Fin 3) 1 2) ![k,m,s] ∧
      satisfies E (stationary (0 : Fin 3) 2) ![k,m,s] ∧
      ¬ satisfies E (reflects (0 : Fin 3) 2) ![k,m,s]

end Specs.JointFoundations.FND02
