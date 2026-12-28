import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Stationarity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def clubCofinality_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k m s,
  satisfies E (regularCardinal (0 : Fin 3)) ![k,m,s] →
  satisfies E (regularCardinal (1 : Fin 3)) ![k,m,s] →
  E m k → satisfies E (club (0 : Fin 3) 2) ![k,m,s] →
  ∃ x, E x s ∧ isCofinality E x m

def continuousCofinalClub_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ a, isOrdSet E a → OrdinalRec.limitAt E a →
  ∀ m, isCofinality E a m → ∃ f s, increasingCofinal E a m f ∧ isRange E f s ∧
    satisfies E (club (0 : Fin 2) 1) ![a,s] ∧
    (∀ x, E x s → ∃ t, isCofinality E x t ∧ E t m) ∧
    ∀ i x, graphValue E f i x →
      (OrdinalRec.limitAt E i →
        ∀ b, E b x → ∃ j y, E j i ∧ graphValue E f j y ∧ E b y) ∧
      (¬ OrdinalRec.limitAt E i → ∃ b, Omega.nextSet E b x)

end Specs.JointFoundations.FND02
