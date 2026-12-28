import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_05

universe w
namespace JointFoundations.FND02.Core

/-- An internal graph enumerates a club avoiding t, with continuity at nonzero limits. -/
def avoidingEnumeration {M : Type w} (E : M → M → Prop) (t a m : M) :=
  ∃ f c, increasingCofinal E a m f ∧ isRange E f c ∧ isClub E a c ∧
    (∀ x, E x c → ¬ E x t) ∧
    ∀ i x, graphValue E f i x → OrdinalRec.limitAt E i →
      ∀ b, E b x → ∃ j y, E j i ∧ graphValue E f j y ∧ E b y

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def splittingPreparation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, regularUncountable E k →
  ∀ s, isStationary E k s →
  ∃ t, setIncl E t s ∧ isStationary E k t ∧ (∀ a, E a t → isLimitOrdinal E a) ∧
    ((∃ m, E m k ∧ ∀ a, E a t → E m a ∧ isCofinality E a m ∧ avoidingEnumeration E t a m) ∨
      ∀ a, E a t → regularUncountable E a ∧ avoidingEnumeration E t a a)

end Specs.JointFoundations.FND02
