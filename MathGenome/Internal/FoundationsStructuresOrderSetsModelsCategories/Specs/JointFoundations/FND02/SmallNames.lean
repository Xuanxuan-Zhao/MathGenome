import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HereditarySize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Mixing

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.SmallNames

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

variable {A : Type w} [Nonempty A] (E : A → A → Prop)

def regularUncountable {α : Type} (k : α) : Form α :=
  regularCardinal k ⊓ exist (omegaSet none ⊓ mem none (some k))

/-- The two parameters are the checked cardinal and the name for the level.
Explicit relabelling keeps the subformulas identical in the generic statement. -/
def assertion : TupleForm 2 :=
  (regularUncountable (0 : Fin 1)).relabel ![0] ⊓
  univ ((mem none (some 1)).iff
    ((memHLevel (0 : Fin 2) 1).relabel ![none,some 0]))

def smallName (P k x : A) :=
  isName E P x ∧ satisfies E (memHLevel 0 1) ![x,k]

def levelName (P o k d : A) :=
  ∀ z, E z d ↔ ∃ x, smallName E P k x ∧ kuratowski E x o z

def ground (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ P R o k, isForcing E P R o →
    satisfies E (regularUncountable 0) ![k] → satisfies E (memHLevel 0 1) ![P,k] →
    ∃ c d, check E N o k c ∧ levelName E P o k d ∧ isName E P d ∧
      ∀ p, E p P → forces E C P R Set.univ ![c,d] (parse assertion) Fin.elim0 p

def actual (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  let B := inner Vmem M
  ∀ P R o k : ↥M, isForcing B P R o →
    satisfies B (regularUncountable 0) ![k] → satisfies B (memHLevel 0 1) ![P,k] →
    ∀ G, isGeneric Vmem M P.val R.val G →
      ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
        ∃ hk : k.val ∈ W, letI : Nonempty ↥W := ⟨⟨k.val,hk⟩⟩
          let l : ↥W := ⟨k.val,hk⟩
          satisfies (inner Vmem W) (regularUncountable 0) ![l] ∧
          ∀ y : ↥W, satisfies (inner Vmem W) (memHLevel 0 1) ![y,l] ↔
            ∃ x : ↥M, smallName B P k x ∧ val Vmem N G x.val y.val

def smallNames_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C N ∧ ground (A := ZFSet.{u}) Vmem C N ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      Decisions.supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      Decisions.result B C N ∧ absolute Vmem N M ∧ ground B C N ∧ actual N M

def groundPre (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ P R o k, (isPreorder E P R ∧ greatest E P R o) →
    satisfies E (regularUncountable 0) ![k] → satisfies E (memHLevel 0 1) ![P,k] →
    ∃ c d, check E N o k c ∧ levelName E P o k d ∧ isName E P d ∧
      ∀ p, E p P → forces E C P R Set.univ ![c,d] (parse assertion) Fin.elim0 p

def actualPre (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  let B := inner Vmem M
  ∀ P R o k : ↥M, (isPreorder B P R ∧ greatest B P R o) →
    satisfies B (regularUncountable 0) ![k] → satisfies B (memHLevel 0 1) ![P,k] →
    ∀ G, isGeneric Vmem M P.val R.val G →
      ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
        ∃ hk : k.val ∈ W, letI : Nonempty ↥W := ⟨⟨k.val,hk⟩⟩
          let l : ↥W := ⟨k.val,hk⟩
          satisfies (inner Vmem W) (regularUncountable 0) ![l] ∧
          ∀ y : ↥W, satisfies (inner Vmem W) (memHLevel 0 1) ![y,l] ↔
            ∃ x : ↥M, smallName B P k x ∧ val Vmem N G x.val y.val

def smallNamesPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    Decisions.result (A := ZFSet.{u}) Vmem C N ∧ groundPre (A := ZFSet.{u}) Vmem C N ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      Decisions.supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → satisfies B choiceAx default →
      Decisions.result B C N ∧ absolute Vmem N M ∧ groundPre B C N ∧ actualPre N M

end Specs.JointFoundations.FND02.SmallNames
