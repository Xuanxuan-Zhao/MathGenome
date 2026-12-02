import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Int.Init
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Relation

namespace TopicsUA.CSP.SmoothWalks

universe u

/-- Traverse an edge in its given direction or against it. -/
inductive Orientation where
  | forward
  | backward
  deriving DecidableEq

namespace Spec

def WordType := Type

abbrev Word : Type := List Orientation

def algebraicLengthType := Word → ℤ

/-- The algebraic length counts forward steps as one and backward steps as minus one. -/
def algebraicLength : Word → ℤ
  | [] => 0
  | .forward :: w => 1 + algebraicLength w
  | .backward :: w => -1 + algebraicLength w

def wordWalkType.{v} := {α : Type v} → (α → α → Prop) → Word → α → α → Prop

/-- Each letter consumes one edge, and the empty word stays at its starting vertex. -/
def wordWalk {α : Type u} (E : α → α → Prop) : Word → α → α → Prop
  | [], a, b => a = b
  | .forward :: w, a, b => ∃ c, E a c ∧ wordWalk E w c b
  | .backward :: w, a, b => ∃ c, E c a ∧ wordWalk E w c b

def smoothType.{v} := {α : Type v} → (α → α → Prop) → Prop

/-- Every vertex has a predecessor and a successor. -/
def smooth {α : Type u} (E : α → α → Prop) : Prop :=
  ∀ a, (∃ b, E b a) ∧ (∃ b, E a b)

def weakComponentType.{v} := {α : Type v} → (α → α → Prop) → α → Set α

def weakComponent {α : Type u} (E : α → α → Prop) (a : α) : Set α :=
  {b | Relation.ReflTransGen (fun x y => E x y ∨ E y x) a b}

def fenceType := ℕ → ℕ → Word

/-- The word obtained by repeating k forward steps followed by k backward steps r times. -/
def fence (k r : ℕ) : Word :=
  (List.replicate r (List.replicate k .forward ++ List.replicate k .backward)).flatten

def WeakComponentIffWordWalk.{v} : Prop :=
  ∀ {α : Type v} {E : α → α → Prop} {a b : α},
    b ∈ weakComponent E a ↔ ∃ w : Word, wordWalk E w a b

def ExpandForward.{v} : Prop :=
  ∀ {α : Type v} {E : α → α → Prop}, smooth E →
    ∀ {w : Word} {n : ℕ} {a b : α}, algebraicLength w = (n : ℤ) →
      wordWalk E (List.replicate n .forward) a b → wordWalk E w a b

def ExpandBackward.{v} : Prop :=
  ∀ {α : Type v} {E : α → α → Prop}, smooth E →
    ∀ {w : Word} {n : ℕ} {a b : α}, algebraicLength w = -(n : ℤ) →
      wordWalk E (List.replicate n .backward) a b → wordWalk E w a b

def UniformReach.{v} : Prop :=
  ∀ {α : Type v} [Finite α] {E : α → α → Prop}, smooth E →
    ∀ {a : α} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
      ∃ w : Word, ∀ b ∈ weakComponent E a, wordWalk E w a b

end Spec
end TopicsUA.CSP.SmoothWalks
