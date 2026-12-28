import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MANameViews

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.MAIteration
namespace Specs.JointFoundations.FND02.MAViewChecks

def facts_type : Prop :=
  ∀ {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop),
    modelsZF E → satisfies E choiceAx default →
    ∀ (C : Atomic.Codes) (N : Names.Codes), laws E N →
    ∀ P R p, isPreorder E P R → greatest E P R p → Mixing.valid E C P R →
    ∀ (G : Set A) {Y : Type w} [Nonempty Y] (J : Y → Y → Prop) (v : A → Y),
    MANameViews.View E C P R G J v →
    ∀ o l z u cw cl t, Omega.leastInductive E o → isSuccessorCardinal E o l →
    Omega.voidSet E z → Omega.nextSet E z u → E z l →
    check E N p o cw → check E N p l cl → check E N p z t →
    (∀ x y, (∀ a, J a x ↔ J a y) → x = y) ∧
    (∀ x y, ∃ b, twoSet J x y b) ∧ Omega.leastInductive J (v cw) ∧
    (∀ x y, trivial J (v t) x y →
      isForcing J x y (v t) ∧ ccc J x y ∧ setIncl J x (v cl)) ∧
    ∀ x y q s, (cohenCopy E o l z u x y ∨ trivial E z x y) →
      check E N p x q → check E N p y s →
      isForcing J (v q) (v s) (v t) ∧ ccc J (v q) (v s) ∧ setIncl J (v q) (v cl)

end Specs.JointFoundations.FND02.MAViewChecks
