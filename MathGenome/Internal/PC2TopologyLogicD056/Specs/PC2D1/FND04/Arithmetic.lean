import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HilbertSyntax
import Mathlib.Data.Finset.Sort

/-! FND04 C03 and D02. P lists the arities in signature order.
An index identifies a letter even when several have the same arity. -/
namespace PC2D1.FND04.Arithmetic
open HilbertSyntax

inductive Op : Nat → Type where
  | zero : Op 0
  | succ : Op 1
  | add : Op 2
  | mul : Op 2
  deriving DecidableEq

abbrev Letter (P : List Nat) (n : Nat) := {i : Fin P.length // P.get i = n}

abbrev lang (P : List Nat) : FirstOrder.Language.{0,0} where
  Functions := Op
  Relations := Letter P

abbrev Tm (P : List Nat) := FOL.Term (lang P)
abbrev Fm (P : List Nat) := Formula (lang P)

variable {P : List Nat}

def zero : Tm P := .func Op.zero Fin.elim0
def succ (t : Tm P) : Tm P := .func Op.succ (fun _ => t)
def add (s t : Tm P) : Tm P := .func Op.add (fun i => if i.val = 0 then s else t)
def mul (s t : Tm P) : Tm P := .func Op.mul (fun i => if i.val = 0 then s else t)

def numeral : Nat → Tm P
  | 0 => zero
  | n+1 => succ (numeral n)

/-- The coding map is supplied by the particular syntax coding in use. -/
def codeNumeral {α : Type} (code : α → Nat) (a : α) : Tm P := numeral (code a)

def allBlock (xs : List Nat) (a : Fm P) : Fm P := xs.foldr Formula.all a
def exBlock (xs : List Nat) (a : Fm P) : Fm P := xs.foldr Formula.ex a

theorem mem_allBlock (xs : List Nat) (a : Fm P) (k : Nat) :
    k ∈ (allBlock xs a).fv ↔ k ∈ a.fv ∧ k ∉ xs := by
  induction xs with
  | nil => simp [allBlock]
  | cons x xs ih =>
    change k ∈ ((allBlock xs a).fv.erase x) ↔ _
    rw [Finset.mem_erase, ih, List.mem_cons]
    grind

def close (a : Fm P) : Sentence (lang P) :=
  ⟨allBlock (a.fv.sort (· ≤ ·)) a, by
    ext k
    simp [mem_allBlock]⟩

def qBodies (P : List Nat) : List (Fm P) :=
  let x : Tm P := .var 0
  let y : Tm P := .var 1
  [(.equal (succ x) zero : Fm P).neg,
   .imp (.equal (succ x) (succ y)) (.equal x y),
   .imp (.neg (.equal x zero)) (.ex 1 (.equal x (succ y))),
   .equal (add x zero) x,
   .equal (add x (succ y)) (succ (add x y)),
   .equal (mul x zero) zero,
   .equal (mul x (succ y)) (add (mul x y) x)]

def Q (P : List Nat) : Theory (lang P) := {s | s ∈ (qBodies P).map close}

def le (s t : Tm P) : Fm P :=
  let z := (s.varFinset ∪ t.varFinset).sup id + 1
  .ex z (.equal (add (.var z) s) t)

def lt (s t : Tm P) : Fm P := le (succ s) t

def comparison (strict : Bool) (s t : Tm P) : Fm P :=
  if strict then lt s t else le s t

def boundedAll (strict : Bool) (x : Nat) (t : Tm P) (a : Fm P) : Fm P :=
  .all x (.imp (comparison strict (.var x) t) a)

def boundedEx (strict : Bool) (x : Nat) (t : Tm P) (a : Fm P) : Fm P :=
  .ex x (.conj (comparison strict (.var x) t) a)

/-- Conjunction and disjunction already expand into negation and implication.
Alpha permits any fresh name for the existential in a comparison. -/
inductive Delta0 : Fm P → Prop where
  | equal (s t : Tm P) : Delta0 (.equal s t)
  | cmp (strict : Bool) (s t : Tm P) : Delta0 (comparison strict s t)
  | neg {a : Fm P} : Delta0 a → Delta0 a.neg
  | imp {a b : Fm P} : Delta0 a → Delta0 b → Delta0 (a.imp b)
  | all (strict : Bool) (x : Nat) (t : Tm P) {a : Fm P} :
      x ∉ t.varFinset → Delta0 a → Delta0 (boundedAll strict x t a)
  | ex (strict : Bool) (x : Nat) (t : Tm P) {a : Fm P} :
      x ∉ t.varFinset → Delta0 a → Delta0 (boundedEx strict x t a)
  | alpha {a b : Fm P} : Delta0 a → a.Alpha b → Delta0 b

def Sigma1 (a : Fm P) : Prop := ∃ xs b, Delta0 b ∧ a = exBlock xs b

def IsArithmetic : Fm P → Prop
  | .atom .. => False
  | .equal .. => True
  | .neg a | .all _ a => IsArithmetic a
  | .imp a b => IsArithmetic a ∧ IsArithmetic b

def inductionAxiom (x : Nat) (a : Fm P) : Sentence (lang P) :=
  close (.imp (.conj (a.inst x zero) (.all x (.imp a (a.inst x (succ (.var x))))))
    (.all x a))

inductive InductionScope where
  | arithmetic
  | expanded

def peano (P : List Nat) (scope : InductionScope) : Theory (lang P) :=
  Q P ∪ {s | ∃ x a, (scope = .expanded ∨ IsArithmetic a) ∧ s = inductionAxiom x a}

def PA := peano [] .arithmetic
def PAX := peano [1] .expanded

def X (t : Tm [1]) : Fm [1] := .atom (n := 1) ⟨0, rfl⟩ (fun _ => t)

def natOp : {n : Nat} → Op n → (Fin n → Nat) → Nat
  | _, .zero, _ => 0
  | _, .succ, v => Nat.succ (v 0)
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1

@[instance_reducible] def standardExpansion (P : List Nat)
    (R : ∀ {n}, Letter P n → (Fin n → Nat) → Prop) : (lang P).Structure Nat where
  funMap := natOp
  RelMap := R

@[instance_reducible] def standard : (lang []).Structure Nat :=
  standardExpansion [] (fun r => Fin.elim0 r.val)

def TrueInNat (a : Fm []) (ρ : Nat → Nat) : Prop :=
  letI := standard
  a.toFOL.Realize ρ

namespace Expected
def OpType := Nat → Type
def OpValue := @PC2D1.FND04.Arithmetic.Op
def LetterType := List Nat → Nat → Type
def langType := List Nat → FirstOrder.Language.{0,0}
def TmType := List Nat → Type
def FmType := List Nat → Type
def zeroType := {P : List Nat} → Tm P
def succType := {P : List Nat} → Tm P → Tm P
def addType := {P : List Nat} → Tm P → Tm P → Tm P
def mulType := {P : List Nat} → Tm P → Tm P → Tm P
def numeralType := {P : List Nat} → Nat → Tm P
def codeNumeralType := {P : List Nat} → {α : Type} → (α → Nat) → α → Tm P
def allBlockType := {P : List Nat} → List Nat → Fm P → Fm P
def exBlockType := {P : List Nat} → List Nat → Fm P → Fm P
def closeType := {P : List Nat} → Fm P → Sentence (lang P)
def qBodiesType := (P : List Nat) → List (Fm P)
def QType := (P : List Nat) → Theory (lang P)
def leType := {P : List Nat} → Tm P → Tm P → Fm P
def ltType := {P : List Nat} → Tm P → Tm P → Fm P
def comparisonType := {P : List Nat} → Bool → Tm P → Tm P → Fm P
def boundedAllType := {P : List Nat} → Bool → Nat → Tm P → Fm P → Fm P
def boundedExType := {P : List Nat} → Bool → Nat → Tm P → Fm P → Fm P
def Delta0Type := {P : List Nat} → Fm P → Prop
def Delta0Value := @PC2D1.FND04.Arithmetic.Delta0
def Sigma1Type := {P : List Nat} → Fm P → Prop
def IsArithmeticType := {P : List Nat} → Fm P → Prop
def inductionAxiomType := {P : List Nat} → Nat → Fm P → Sentence (lang P)
def InductionScopeType := Type
def InductionScopeValue := @PC2D1.FND04.Arithmetic.InductionScope
def peanoType := (P : List Nat) → InductionScope → Theory (lang P)
def PAType := Theory (lang [])
def PAXType := Theory (lang [1])
def XType := Tm [1] → Fm [1]
def natOpType := {n : Nat} → Op n → (Fin n → Nat) → Nat
def standardExpansionType := (P : List Nat) → (∀ {n}, Letter P n → (Fin n → Nat) → Prop) → (lang P).Structure Nat
def standardType := (lang []).Structure Nat
def TrueInNatType := Fm [] → (Nat → Nat) → Prop
end Expected
end PC2D1.FND04.Arithmetic
