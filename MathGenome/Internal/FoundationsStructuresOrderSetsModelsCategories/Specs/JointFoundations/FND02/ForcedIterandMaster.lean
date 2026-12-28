import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TwoStep

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.ForcedIterandMaster
open MasterSuccessor
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

def reflectsTheory_type :=
  ∀ {A : Type w} [Nonempty A] {n : ℕ}, (A → A → Prop) → Atomic.Codes → A → A → A →
    (Fin n → A) → ∀ {Y : Type w} [Nonempty Y], (Y → Y → Prop) → (Fin n → Y) → Prop

def reflectsTheory_value : reflectsTheory_type.{w} :=
  fun {_} [_] {_} E C P R p v {_} [_] D w =>
    ∀ {m : ℕ} (φ : TupleForm m) (j : Fin m → _),
      forces E C P R Set.univ (v ∘ j) (parse φ) Fin.elim0 p →
      Core.satisfies D φ (w ∘ j)

def support (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
    Decisions.supported.{u} (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)

def facts (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let B := inner Vmem M
    modelsZF B → Core.satisfies B choiceAx default →
    Decisions.result B C L ∧ absolute Vmem L M ∧ SmallNames.ground B C L ∧ SmallNames.actual L M

def preorder_type : Prop :=
  ∀ {C : Atomic.Codes} {L : Names.Codes} {n m : ℕ}
    {X : Type (u+1)} [Nonempty X] {B : X → X → Prop} {P R o p : X},
    support.{u} C L → facts.{u} C L → laws (M := ZFSet.{u}) Vmem L →
    WellFounded B → modelsZF B → Core.satisfies B choiceAx default →
    Decisions.result B C L → isPreorder B P R → greatest B P R o → B p P →
    ∀ (v : Fin n → X), (∀ i, isName B P (v i)) →
    ∀ (φ : TupleForm m) (j : Fin m → Fin n),
    (∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory_value B C P R p v (inner Vmem W) w →
        Core.satisfies (inner Vmem W) φ (w ∘ j)) →
    forces B C P R Set.univ (v ∘ j) (parse φ) Fin.elim0 p

def extract_type : Prop :=
  ∀ {C : Atomic.Codes} {L : Names.Codes}
    {X : Type (u+1)} [Nonempty X] {B : X → X → Prop} {P R o b : X},
    support.{u} C L → facts.{u} C L → laws (M := ZFSet.{u}) Vmem L →
    WellFounded B → modelsZF B → Core.satisfies B choiceAx default →
    Decisions.result B C L → isPreorder B P R → greatest B P R o → B b P →
    ∀ (K : SyntaxPrograms.{u+1}) (u s k l z : X),
    isName B P u → isName B P s → isName B P k → isName B P l → isName B P z →
    forces B C P R Set.univ ![u,s,k] (parse (localProper K.val)) Fin.elim0 b →
    forces B C P R Set.univ ![l,k] (parse (LiftMaster.assertion K.val)) Fin.elim0 b →
    Atomic.test B C.member P R u l b → Atomic.test B C.member P R s l b →
    Atomic.test B C.member P R z l b → Atomic.test B C.member P R z u b →
    ∃ v m, B v P ∧ stronger B R v b ∧ isName B P m ∧ Atomic.test B C.member P R m u v ∧
      TwoStep.below B C P R u s m z v ∧
      forces B C P R Set.univ ![u,s,l,m] (parse (masterF 0 1 2 3)) Fin.elim0 v

end Specs.JointFoundations.FND02.ForcedIterandMaster
