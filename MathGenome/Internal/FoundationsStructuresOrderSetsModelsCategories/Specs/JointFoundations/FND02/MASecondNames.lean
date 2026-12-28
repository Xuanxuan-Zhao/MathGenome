import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.Reduction

namespace Specs.JointFoundations.FND02.MASecondNames

def generators_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ k Q S T F, isOrdSet E k → Core.Iterations.inputs E k Q S T →
    System E C false k Q S T F → factors E C F Q S T → Results E C F Q S T →
    ∀ b j P R B U V D q d, E b k → Omega.nextSet E b j → (E j k ∨ j = k) →
    stage E F b P R B → stage E F k U V D → graphValue E Q b q → graphValue E S b d →
    ∀ f r, Core.Iterations.Projection E P R U V f r →
    (∀ p a, graphValue E f p a ↔ E p P ∧ E a U ∧ pad E T b k p a) →
    (∀ a p, graphValue E r a p ↔ E a U ∧ isRestriction E a b p) →
    ∀ c, translates E P U (graphValue E f) (trName E c f) →
    ∃ I J n, Core.TwoStep.Iteration E C P R q d B I J ∧ isName E U n ∧
      ∀ G, genericOver E U V G → ∃ K, genericOver E I J K ∧
        Core.TwoStep.first E P R I K = direct E r G ∧
        ∀ y, (∃ p ∈ G, graphValue E n y p) ↔
          ∃ a ∈ K, ∃ p x, kuratowski E p x a ∧ trName E c f x y

end Specs.JointFoundations.FND02.MASecondNames
