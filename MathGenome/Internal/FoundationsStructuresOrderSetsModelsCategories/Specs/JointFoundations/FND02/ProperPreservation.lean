import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open Specs.JointFoundations.FND02.Decisions
namespace Specs.JointFoundations.FND02.Preservation
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s3" x:max => some (some (some x))

def edge {α : Type} (rev : Bool) (f x y : α) : Form α :=
  if rev then Core.eval f y x else Core.eval f x y

/-- A single-valued subrelation on ω × ω₁ with cofinal image.
The reversed case includes the converse of any injection ω₁ → ω. -/
def unbounded (rev : Bool) : TupleForm 3 :=
  ball 1 (ball (some 2) (ball (some (some 2))
    ((edge rev (s3 0) v2 v1 ⊓ edge rev (s3 0) v2 v0).imp (Core.eq v1 v0)))) ⊓
  ball 2 (bex (some 1) (bex (some (some 2))
    (edge rev (s3 0) v1 v0 ⊓ (mem v2 v0 ⊔ Core.eq v2 v0))))

def injection : TupleForm 3 :=
  functionGraph 0 1 ⊓
  Core.univ (Core.univ ((Core.eval (some (some 0)) v1 v0).imp (mem v0 (some (some 2))))) ⊓
  Core.univ (Core.univ (Core.univ
    ((Core.eval (s3 0) v2 v0 ⊓ Core.eval (s3 0) v1 v0).imp (Core.eq v2 v1))))

variable {A : Type w} [Nonempty A] (E : A → A → Prop)
def ground (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ (K : SyntaxPrograms.{w}) P R t o b, isForcing E P R t → proper E K P R →
    Omega.leastInductive E o → isSuccessorCardinal E o b →
    ∀ co cb, check E L t o co → check E L t b cb →
      (∀ p, E p P → ∀ f, isName E P f → ∀ rev,
        ¬ forced E C (unbounded rev) P R f co cb p) ∧
      ∀ a, E a b → ∃ f ca cf, check E L t a ca ∧ check E L t f cf ∧
        ∀ p, E p P → forced E C injection P R cf ca co p

def properPreservation_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes),
    result (A := ZFSet.{u}) Vmem C L ∧ evaluations (M := ZFSet.{u}) Vmem L ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)) ∧
    ground (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default →
      result (B M) C L ∧ absolute Vmem L M ∧ ground (B M) C L ∧
      ∀ (K : SyntaxPrograms.{u+1}) P R t o b, isForcing (B M) P R t →
        proper (B M) K P R → Omega.leastInductive (B M) o → isSuccessorCardinal (B M) o b →
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y) ∧
            transSet Vmem W ∧ ∃ j : ↥M → ↥W, (∀ x, (j x).val = x.val) ∧
              (∀ f rev, ¬ truth (B W) (unbounded rev) ![f,j o,j b]) ∧
              ¬ injectsInto (B W) (j b) (j o) ∧
              ∀ a, (B W) a (j b) → injectsInto (B W) a (j o)

def groundPreorder (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ (K : SyntaxPrograms.{w}) P R t o b, (isPreorder E P R ∧ greatest E P R t) → proper E K P R →
    Omega.leastInductive E o → isSuccessorCardinal E o b →
    ∀ co cb, check E L t o co → check E L t b cb →
      (∀ p, E p P → ∀ f, isName E P f → ∀ rev,
        ¬ forced E C (unbounded rev) P R f co cb p) ∧
      ∀ a, E a b → ∃ f ca cf, check E L t a ca ∧ check E L t f cf ∧
        ∀ p, E p P → forced E C injection P R cf ca co p

def properPreorderPreservation_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes),
    result (A := ZFSet.{u}) Vmem C L ∧ evaluations (M := ZFSet.{u}) Vmem L ∧
    (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)) ∧
    groundPreorder (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default →
      result (B M) C L ∧ absolute Vmem L M ∧ groundPreorder (B M) C L ∧
      ∀ (K : SyntaxPrograms.{u+1}) P R t o b, (isPreorder (B M) P R ∧ greatest (B M) P R t) →
        proper (B M) K P R → Omega.leastInductive (B M) o → isSuccessorCardinal (B M) o b →
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y) ∧
            transSet Vmem W ∧ ∃ j : ↥M → ↥W, (∀ x, (j x).val = x.val) ∧
              (∀ f rev, ¬ truth (B W) (unbounded rev) ![f,j o,j b]) ∧
              ¬ injectsInto (B W) (j b) (j o) ∧
              ∀ a, (B W) a (j b) → injectsInto (B W) a (j o)
end Specs.JointFoundations.FND02.Preservation
