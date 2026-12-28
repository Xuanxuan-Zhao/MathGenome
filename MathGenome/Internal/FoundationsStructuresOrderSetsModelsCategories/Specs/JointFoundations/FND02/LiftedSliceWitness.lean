import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcedIterandMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LabelledSliceName

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.LiftedSliceWitness
open SmallNames MasterSuccessor ForcedIterandMaster

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

def liftedSliceWitness_type : Prop :=
  ∀ {C : Atomic.Codes} {L : Names.Codes}
    {X : Type (u+1)} [Nonempty X] (E : X → X → Prop)
    (K : SyntaxPrograms.{u+1}) (P R o k θ N i W U S t l r v m : X),
    support.{u} C L → facts.{u} C L → laws (M := ZFSet.{u}) Vmem L →
    modelsZF E → satisfies E choiceAx default → WellFounded E → Decisions.result E C L →
    isPreorder E P R → greatest E P R o →
    satisfies E (regularUncountable 0) ![k] → satisfies E (regularUncountable 0) ![θ] →
    (∃ H, satisfies E (hLevel 0 1) ![k,H] ∧ satisfies E (memHLevel 0 1) ![H,θ]) →
    properModel E K P R θ N → satisfies E (memHLevel 0 1) ![P,k] →
    E i N → E W N → satisfies E (memHLevel 0 1) ![W,k] →
    (∀ x, E x W → ∃ w z, isRestriction E x i w ∧ E w P ∧ graphValue E x i z ∧
      (∀ z', graphValue E x i z' → z' = z) ∧ smallName E P k z ∧ Atomic.test E C.member P R z U w) →
    (∀ p y, E p P → isName E P y → Atomic.test E C.member P R y U p →
      ∃ x w z, E x W ∧ isRestriction E x i w ∧ graphValue E x i z ∧
        stronger E R w p ∧ TwoStep.below E C P R U S z y w) →
    TwoStep.Factor E C P R U S t → E U N → smallName E P k U → E S N → smallName E P k S →
    isName E P l → E r P →
    (∃ c, check E L o k c ∧ forces E C P R Set.univ ![l,c]
      (parse (LiftMaster.assertion K.val)) Fin.elim0 r) →
    (∀ d, E d N → smallName E P k d → ∀ q, E q P → Atomic.test E C.member P R d l q) →
    E v P → stronger E R v r → isName E P m → Atomic.test E C.member P R m U v →
    forces E C P R Set.univ ![U,S,l,m] (parse (masterF 0 1 2 3)) Fin.elim0 v →
    ∀ p y, E p P → stronger E R p v → isName E P y → Atomic.test E C.member P R y U p →
      TwoStep.below E C P R U S y m p →
      ∃ q a c h, E q P ∧ stronger E R q p ∧ isName E P a ∧
        Atomic.test E C.member P R a l q ∧ check E L o W c ∧ Atomic.test E C.member P R a c q ∧
        isName E P h ∧ Atomic.test E C.member P R h U q ∧ TwoStep.below E C P R U S h y q ∧
        Atomic.denseAt E P R (fun e => ∃ x w z, E x W ∧ decides E C L P R o a e x ∧
          isRestriction E x i w ∧ graphValue E x i z ∧ stronger E R e w ∧
          TwoStep.below E C P R U S h z e) q

end Specs.JointFoundations.FND02.LiftedSliceWitness
