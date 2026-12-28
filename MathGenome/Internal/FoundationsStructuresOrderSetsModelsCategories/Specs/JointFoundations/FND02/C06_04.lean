import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CccCover
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.NiceNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
namespace Specs.JointFoundations.FND02.Ccc
open Decisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def card : TupleForm 3 := initialOrdinal 1
def cf : TupleForm 3 := cofinality 1 2

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)

def decides (φ : TupleForm 3) :=
  ∀ P R o p a k ca ck, isForcing E P R o → ccc E P R → E p P →
    check E N o a ca → check E N o k ck →
    (Core.truth E φ ![a,a,k] → forced E C φ P R ca ca ck p) ∧
    (¬ Core.truth E φ ![a,a,k] → forced E C φ.not P R ca ca ck p)

def assertions := satisfies E choiceAx default → decides E C N card ∧ decides E C N cf

def agreement (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  satisfies (B M) choiceAx default →
  ∀ P R o : ↥M, isForcing (B M) P R o → ccc (B M) P R →
  ∀ G, isGeneric Vmem M P.val R.val G →
  ∀ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
  ∀ (a k : ↥M) (b l : ↥W), a.val = b.val → k.val = l.val →
    (isInitial (B M) a ↔ isInitial (B W) b) ∧
    (isCofinality (B M) a k ↔ isCofinality (B W) b l)

def preservation_type : Prop :=
  Nice.niceNames_type.{u} ∧
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧ evaluations (M := ZFSet.{u}) Vmem N ∧
    (∀ P R, Atomic.clauses (M := ZFSet.{u}) Vmem C P R) ∧
    assertions (A := ZFSet.{u}) Vmem C N ∧
    supported.{u} (fun M _ => laws (B M) N ∧ absolute Vmem N M ∧ extensionFacts N M ∧
      assertions (B M) C N ∧ agreement N M) ∧
    ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => forcingConclusion C N φ f M)

end Specs.JointFoundations.FND02.Ccc
