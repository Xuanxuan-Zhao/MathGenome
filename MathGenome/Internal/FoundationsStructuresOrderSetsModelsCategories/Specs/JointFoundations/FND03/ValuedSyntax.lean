import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Valuation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sorted
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RingTranslation

noncomputable section
namespace JointFoundations.FND03.ValuedSyntax
open Sorted RingTranslation FirstOrder Valued
universe u
variable {K : Type u} [Field K] (A : ValuationSubring K)

abbrev divLanguage := expanded
@[instance_reducible] def divStructure : divLanguage.Structure K := model (divRel A.valuation)

inductive VFSort where
  | field | residueField | group
  deriving DecidableEq

open VFSort

/-- The flag enables just the angular component symbol. -/
inductive Func (flag : Bool) : (n : ℕ) → (Fin n → VFSort) → VFSort → Type
  | vf {n} (f : ringFunc n) : Func flag n (fun _ => field) field
  | rf {n} (f : ringFunc n) : Func flag n (fun _ => residueField) residueField
  | zero : Func flag 0 (fun _ => group) group
  | infinity : Func flag 0 (fun _ => group) group
  | add : Func flag 2 (fun _ => group) group
  | neg : Func flag 1 (fun _ => group) group
  | val : Func flag 1 (fun _ => field) group
  | res : Func flag 1 (fun _ => field) residueField
  | ac (enabled : flag = true) : Func flag 1 (fun _ => field) residueField

inductive Rel : (n : ℕ) → (Fin n → VFSort) → Type
  | le : Rel 2 (fun _ => group)

abbrev signature (flag : Bool) : Signature := ⟨VFSort, Func flag, Rel⟩

abbrev domain : VFSort → Type u
  | field => K
  | residueField => Residue A
  | group => WithTop (Gamma A)

abbrev Angular := {ac : K → Residue A // IsAngularComponent A ac}

def interpretFunc {flag : Bool} (c : flag = true → Angular A) :
    ∀ {n a s}, Func flag n a s → ((j : Fin n) → domain A (a j)) → domain A s
  | _, _, _, .vf f, x => (pureModel K).funMap f x
  | _, _, _, .rf f, x => (pureModel (Residue A)).funMap f x
  | _, _, _, .zero, _ => (0 : WithTop (Gamma A))
  | _, _, _, .infinity, _ => (⊤ : WithTop (Gamma A))
  | _, _, _, .add, x => (x 0 : WithTop (Gamma A)) + x 1
  | _, _, _, .neg, x => -(x 0 : WithTop (Gamma A))
  | _, _, _, .val, x => value A (x 0)
  | _, _, _, .res, x => residue A (x 0)
  | _, _, _, .ac h, x => (c h).val (x 0)

def interpretRel : ∀ {n a}, Rel n a → ((j : Fin n) → domain A (a j)) → Prop
  | _, _, .le, x => (x 0 : WithTop (Gamma A)) ≤ x 1

def structureOf {flag : Bool} (c : flag = true → Angular A) : Model (signature flag) where
  D := domain A
  inhabitedSort := by
    intro s
    cases s <;> simp only [domain] <;> infer_instance
  func := interpretFunc A c
  rel := interpretRel A

def threeSorted := structureOf A (flag := false) (fun h => nomatch h)
def denefPas (ac : Angular A) := structureOf A (flag := true) (fun _ => ac)

def divLanguageType := Language.{0,0}
def divStructureType := ∀ {K : Type u} [Field K], ValuationSubring K → divLanguage.Structure K
def signatureType := Bool → Signature.{0,0}
def threeSortedType := ∀ {K : Type u} [Field K], ValuationSubring K → Model.{0,0,u} (signature false)
def denefPasType := ∀ {K : Type u} [Field K] (A : ValuationSubring K),
  Angular A → Model.{0,0,u} (signature true)

def zeroDividesType : Prop := ∀ {K : Type u} [Field K] (A : ValuationSubring K) (b : K),
  Divides A 0 b ↔ b = 0
def idealTestType : Prop := ∀ {K : Type u} [Field K] (A : ValuationSubring K) (x : K),
  (∃ a : A, (a : K) = x ∧ a ∈ maximalIdeal A) ↔ Divides A 1 x ∧ ¬ Divides A x 1
def unitTestType : Prop := ∀ {K : Type u} [Field K] (A : ValuationSubring K) (x : A),
  IsUnit x ↔ value A x = 0
def residueAngularType : Prop := by
  classical
  exact ∀ {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A) (x : K),
    residue A x = if value A x = 0 then ac.val x else 0
def splitValueType : Prop := ∀ {K : Type u} [Field K] (A : ValuationSubring K)
    (P : WithTop (Gamma A) → Prop),
  ((∃ x, P x) ↔ P ⊤ ∨ ∃ g : Gamma A, P ↑g) ∧
  ((∀ x, P x) ↔ P ⊤ ∧ ∀ g : Gamma A, P ↑g)

end JointFoundations.FND03.ValuedSyntax
