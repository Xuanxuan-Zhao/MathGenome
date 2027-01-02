import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

namespace PC2D1.FND04.Modal

universe u v

abbrev Atom := ℕ

inductive Formula where
  | atom (p : Atom)
  | bot
  | top
  | neg (A : Formula)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | imp (A B : Formula)
  | iff (A B : Formula)
  | box (A : Formula)
  deriving DecidableEq

namespace Formula

def dia (A : Formula) : Formula := neg (box (neg A))

/-- Distinct subformulas, including the whole formula. Diamond is already expanded. -/
def subformulas : Formula → Finset Formula
  | atom p => {atom p}
  | bot => {bot}
  | top => {top}
  | neg A => insert (neg A) A.subformulas
  | box A => insert (box A) A.subformulas
  | conj A B => insert (conj A B) (A.subformulas ∪ B.subformulas)
  | disj A B => insert (disj A B) (A.subformulas ∪ B.subformulas)
  | imp A B => insert (imp A B) (A.subformulas ∪ B.subformulas)
  | iff A B => insert (iff A B) (A.subformulas ∪ B.subformulas)

def depth : Formula → ℕ
  | atom _ | bot | top => 0
  | neg A => A.depth
  | box A => A.depth + 1
  | conj A B | disj A B | imp A B | iff A B => max A.depth B.depth

def atoms : Formula → Finset Atom
  | atom p => {p}
  | bot | top => ∅
  | neg A | box A => A.atoms
  | conj A B | disj A B | imp A B | iff A B => A.atoms ∪ B.atoms

def over (S : Set Atom) (A : Formula) : Prop := ∀ p ∈ A.atoms, p ∈ S

end Formula

structure Frame where
  W : Type u
  inhabitedWorlds : Nonempty W
  R : W → W → Prop

attribute [instance] Frame.inhabitedWorlds

structure Model extends Frame.{u} where
  val : Atom → Set W

namespace Model

def Sat (M : Model) (w : M.W) : Formula → Prop
  | .atom p => w ∈ M.val p
  | .bot => False
  | .top => True
  | .neg A => ¬ M.Sat w A
  | .conj A B => M.Sat w A ∧ M.Sat w B
  | .disj A B => M.Sat w A ∨ M.Sat w B
  | .imp A B => M.Sat w A → M.Sat w B
  | .iff A B => M.Sat w A ↔ M.Sat w B
  | .box A => ∀ v, M.R w v → M.Sat v A

def reachable (M : Model) (w : M.W) : Set M.W := Relation.ReflTransGen M.R w

def generated (M : Model) (w : M.W) : Model where
  W := ↥(M.reachable w)
  inhabitedWorlds := ⟨⟨w, Relation.ReflTransGen.refl⟩⟩
  R x y := M.R x.val y.val
  val p := {x | x.val ∈ M.val p}

def Agree (S : Set Atom) (M : Model.{u}) (N : Model.{v}) (x : M.W) (y : N.W) : Prop :=
  ∀ A : Formula, A.over S → (M.Sat x A ↔ N.Sat y A)

def Bisimulation (S : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) : Prop :=
  ∀ x y, Z x y →
    (∀ p ∈ S, x ∈ M.val p ↔ y ∈ N.val p) ∧
    (∀ x', M.R x x' → ∃ y', N.R y y' ∧ Z x' y') ∧
    (∀ y', N.R y y' → ∃ x', M.R x x' ∧ Z x' y')

end Model

def Frame.Valid (F : Frame) (A : Formula) : Prop :=
  ∀ (V : Atom → Set F.W) (w : F.W), (Model.mk F V).Sat w A

def LocalConsequence (C : Frame.{u} → Prop) (Γ : Set Formula) (A : Formula) : Prop :=
  ∀ M : Model.{u}, C M.toFrame → ∀ w : M.W, (∀ B ∈ Γ, M.Sat w B) → M.Sat w A

end PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal.Expected

universe u v

def atomNameType := Type
def atomNameValue : Type := Atom

def syntaxTreeType := Type
def syntaxTreeValue : Type := Formula

def kripkeFrameType := Type (u+1)
def kripkeFrameValue : Type (u+1) := Frame.{u}

def kripkeModelType := Type (u+1)
def kripkeModelValue : Type (u+1) := Model.{u}

def diamondType := Formula → Formula
def diamondValue : Formula → Formula := Formula.dia

def subformulasType := Formula → Finset Formula
def subformulasValue : Formula → Finset Formula := Formula.subformulas

def modalDepthType := Formula → ℕ
def modalDepthValue : Formula → ℕ := Formula.depth

def atomsType := Formula → Finset Atom
def atomsValue : Formula → Finset Atom := Formula.atoms

def overType := Set Atom → Formula → Prop
def overValue : Set Atom → Formula → Prop := Formula.over

def satisfactionType := (M : Model.{u}) → M.W → Formula → Prop
def satisfactionValue : (M : Model.{u}) → M.W → Formula → Prop := Model.Sat.{u}

def reachableType := (M : Model.{u}) → M.W → Set M.W
def reachableValue : (M : Model.{u}) → M.W → Set M.W := Model.reachable.{u}

def generatedType := (M : Model.{u}) → M.W → Model.{u}
def generatedValue : (M : Model.{u}) → M.W → Model.{u} := Model.generated.{u}

def agreementType := Set Atom → (M : Model.{u}) → (N : Model.{v}) → M.W → N.W → Prop
def agreementValue : Set Atom → (M : Model.{u}) → (N : Model.{v}) → M.W → N.W → Prop := Model.Agree.{u,v}

def bisimulationType := Set Atom → (M : Model.{u}) → (N : Model.{v}) → (M.W → N.W → Prop) → Prop
def bisimulationValue : Set Atom → (M : Model.{u}) → (N : Model.{v}) → (M.W → N.W → Prop) → Prop := Model.Bisimulation.{u,v}

def validType := Frame.{u} → Formula → Prop
def validValue : Frame.{u} → Formula → Prop := Frame.Valid.{u}

def localConsequenceType := (Frame.{u} → Prop) → Set Formula → Formula → Prop
def localConsequenceValue : (Frame.{u} → Prop) → Set Formula → Formula → Prop := LocalConsequence.{u}

end PC2D1.FND04.Modal.Expected
