import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.List.OfFn

/-! External words and paths. These are independent of any arithmetic coding. -/
namespace PC2D1.FND05.SequenceTrees
universe u v

abbrev Word (α : Type u) := List α
abbrev Stream (α : Type u) := ℕ → α

/-- These abbreviations inherit the product topologies of discrete factors. -/
abbrev Baire := Stream ℕ
abbrev Cantor := Stream Bool

def initial {α : Type u} (x : Stream α) (n : ℕ) : Word α :=
  List.ofFn fun i : Fin n => x i.val

def cylinder {α : Type u} (s : Word α) : Set (Stream α) :=
  {x | initial x s.length = s}

def IsTree {α : Type u} (T : Set (Word α)) : Prop :=
  ∀ ⦃s t : Word α⦄, List.IsPrefix s t → t ∈ T → s ∈ T

abbrev Tree (α : Type u) := {T : Set (Word α) // IsTree T}

def body {α : Type u} (T : Tree α) : Set (Stream α) :=
  {x | ∀ n, initial x n ∈ T.val}

def sync {α : Type u} {β : Type v} (x : Stream α) (y : Stream β) : Stream (α × β) :=
  fun i => (x i, y i)

def projection {α : Type u} {β : Type v} (T : Tree (α × β)) : Set (Stream α) :=
  {x | ∃ y, sync x y ∈ body T}

namespace Expected
def WordType := Type u → Type u
def StreamType := Type u → Type u
def BaireType := Type
def CantorType := Type
def initialType := {α : Type u} → Stream α → ℕ → Word α
def cylinderType := {α : Type u} → Word α → Set (Stream α)
def IsTreeType := {α : Type u} → Set (Word α) → Prop
def TreeType := Type u → Type u
def bodyType := {α : Type u} → Tree α → Set (Stream α)
def syncType := {α : Type u} → {β : Type v} → Stream α → Stream β → Stream (α × β)
def projectionType := {α : Type u} → {β : Type v} → Tree (α × β) → Set (Stream α)

def cylinder_initial : Prop :=
  ∀ {α : Type u} (x : Stream α) (n : ℕ), cylinder (initial x n) = PiNat.cylinder x n

def mem_projection : Prop :=
  ∀ {α : Type u} {β : Type v} (T : Tree (α × β)) (x : Stream α),
    x ∈ projection T ↔ ∃ y : Stream β, ∀ n : ℕ,
      (List.ofFn fun i : Fin n => (x i.val, y i.val)) ∈ T.val
end Expected
end PC2D1.FND05.SequenceTrees
