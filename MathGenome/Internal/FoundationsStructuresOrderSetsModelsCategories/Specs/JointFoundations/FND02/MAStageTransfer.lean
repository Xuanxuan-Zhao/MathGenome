import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAIteration

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax JointFoundations.FND02.Core.MAIteration

namespace JointFoundations.FND02.Core.MAStageTransfer
variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes)

def Safe (P R q s t cl cw : A) :=
  TwoStep.Factor E C P R q s t ∧ Successor.forcedCcc E C P R q s cw ∧
  ∀ x a, isName E P x → E a P → Atomic.test E C.member P R x q a →
    Atomic.test E C.member P R x cl a

def Tests (N : Names.Codes) (φ : Form (Fin 6)) (o l z u : A) :=
  ∀ P R p cw cl t, isPreorder E P R → greatest E P R p → Mixing.valid E C P R →
    check E N p o cw → check E N p l cl → check E N p z t →
    (∀ x y q s, check E N p x q → check E N p y s →
      (cohenCopy E o l z u x y ∨ MAIteration.trivial E z x y) →
      Safe E C P R q s t cl cw) ∧
    ∀ m cu, isName E P m → check E N p u cu →
      ∃ q s, forces E C P R Set.univ ![m,cl,t,cu,q,s] (parse φ) Fin.elim0 p ∧
        Safe E C P R q s t cl cw

end JointFoundations.FND02.Core.MAStageTransfer

namespace Specs.JointFoundations.FND02.MAStageTransfer
open JointFoundations.FND02.Core.MAStageTransfer

def lift_type : Prop :=
  ∀ (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)),
  (∀ {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop) o l z u,
    modelsZF E → satisfies E choiceAx default → laws E N → Omega.leastInductive E o →
    isSuccessorCardinal E o l → Omega.voidSet E z → Omega.nextSet E z u → E z l →
    Tests E C N φ o l z u) →
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) o l z u,
    modelsZF E → satisfies E choiceAx default → laws E N → Omega.leastInductive E o →
    isSuccessorCardinal E o l → Omega.voidSet E z → Omega.nextSet E z u → E z l →
    Tests E C N φ o l z u
end Specs.JointFoundations.FND02.MAStageTransfer
