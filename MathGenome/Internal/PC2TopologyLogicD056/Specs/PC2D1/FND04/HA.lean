import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

/-! FND04 C06. Natural deduction arithmetic uses primitive conjunction
and falsity. The extra predicate in the expanded language has no axioms. -/
namespace PC2D1.FND04.HA
open Arithmetic

abbrev Form (P : List Nat) := FOL.WithEq (lang P)

variable {P : List Nat}

def X (t : Tm [1]) : Form [1] := .atom (n := 1) ⟨0, rfl⟩ (fun _ => t)

def basic (P : List Nat) : List (Form P) :=
  let x : Tm P := .var 0
  let y : Tm P := .var 1
  [.all 0 (.neg (.equal rfl (succ x) zero)),
   .all 0 (.all 1 (.imp (.equal rfl (succ x) (succ y)) (.equal rfl x y))),
   .all 0 (.equal rfl (add x zero) x),
   .all 0 (.all 1 (.equal rfl (add x (succ y)) (succ (add x y)))),
   .all 0 (.equal rfl (mul x zero) zero),
   .all 0 (.all 1 (.equal rfl (mul x (succ y)) (add (mul x y) x)))]

def universalClosure (A : Form P) : Form P :=
  (A.fv.sort (· ≤ ·)).foldr FOL.Formula.all A

def inductionAxiom (x : Nat) (A : Form P) : Form P :=
  universalClosure (.imp (.conj (A.inst x zero)
    (.all x (.imp A (A.inst x (succ (.var x)))))) (.all x A))

def axioms (P : List Nat) : Set (Form P) :=
  {B | B ∈ basic P ∨ ∃ x A, B = inductionAxiom x A}

/-- Only a finite labelled context from the union is used in any deduction. -/
def derives (classicalRules : Bool) (Γ : Set (Form P)) (A : Form P) : Prop :=
  Deductions.Derives classicalRules (axioms P ∪ Γ) A

def HA : Set (Form []) → Form [] → Prop := derives false
def PA : Set (Form []) → Form [] → Prop := derives true
def HAX : Set (Form [1]) → Form [1] → Prop := derives false
def PAX : Set (Form [1]) → Form [1] → Prop := derives true

inductive NegativeFrom (extra : Set (Form P)) : Form P → Prop where
  | equal (s t : Tm P) : NegativeFrom extra (.equal rfl s t)
  | bot : NegativeFrom extra .bot
  | base {A} : A ∈ extra → NegativeFrom extra A
  | conj {A B} : NegativeFrom extra A → NegativeFrom extra B → NegativeFrom extra (.conj A B)
  | imp {A B} : NegativeFrom extra A → NegativeFrom extra B → NegativeFrom extra (.imp A B)
  | all (x : Nat) {A} : NegativeFrom extra A → NegativeFrom extra (.all x A)

def Negative : Form [] → Prop := NegativeFrom ∅
def NegativeX : Form [1] → Prop := NegativeFrom {A | ∃ t, A = (X t).neg}

namespace Expected
def FormType := List Nat → Type
def XType := Tm [1] → Form [1]
def basicType := (P : List Nat) → List (Form P)
def universalClosureType := {P : List Nat} → Form P → Form P
def inductionAxiomType := {P : List Nat} → Nat → Form P → Form P
def axiomsType := (P : List Nat) → Set (Form P)
def derivesType := {P : List Nat} → Bool → Set (Form P) → Form P → Prop
def HAType := Set (Form []) → Form [] → Prop
def PAType := Set (Form []) → Form [] → Prop
def HAXType := Set (Form [1]) → Form [1] → Prop
def PAXType := Set (Form [1]) → Form [1] → Prop
def NegativeFromType := {P : List Nat} → Set (Form P) → Form P → Prop
def NegativeFromValue := @PC2D1.FND04.HA.NegativeFrom
def NegativeType := Form [] → Prop
def NegativeXType := Form [1] → Prop
end Expected
end PC2D1.FND04.HA
