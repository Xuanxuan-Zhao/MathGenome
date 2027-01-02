import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-! FND04 D02. Indices count binders outwards from zero. The open summand
has at least one variable, so the only closed terms are numerals. -/
namespace PC2D1.FND04.OmegaCalc
open Arithmetic
universe u

inductive OpenTerm (d : Nat) where
  | var (i : Fin d)
  | succ (a : OpenTerm d)
  | left (op : Op 2) (a : OpenTerm d) (b : Nat)
  | right (op : Op 2) (a : Nat) (b : OpenTerm d)
  | both (op : Op 2) (a b : OpenTerm d)

abbrev Term (d : Nat) := Nat ⊕ OpenTerm d

variable {d e : Nat}

def next : Term d → Term d
  | .inl n => .inl (n+1)
  | .inr a => .inr (.succ a)

def binary (op : Op 2) : Term d → Term d → Term d
  | .inl a, .inl b => .inl (natOp op fun i => if i.val = 0 then a else b)
  | .inr a, .inl b => .inr (.left op a b)
  | .inl a, .inr b => .inr (.right op a b)
  | .inr a, .inr b => .inr (.both op a b)

def subOpen (σ : Fin d → Term e) : OpenTerm d → Term e
  | .var i => σ i
  | .succ a => next (subOpen σ a)
  | .left op a b => binary op (subOpen σ a) (.inl b)
  | .right op a b => binary op (.inl a) (subOpen σ b)
  | .both op a b => binary op (subOpen σ a) (subOpen σ b)

def subTerm (σ : Fin d → Term e) : Term d → Term e
  | .inl n => .inl n
  | .inr a => subOpen σ a

def shift : Term d → Term (d+1) :=
  subTerm (fun i => .inr (.var i.succ))

def liftSub (σ : Fin d → Term e) : Fin (d+1) → Term (e+1) :=
  Fin.cases (.inr (.var 0)) (fun i => shift (σ i))

/-- True denotes positive polarity on literals, conjunction on binary
nodes and universal quantification on binders. -/
inductive Form : Nat → Type where
  | eq {d : Nat} (pos : Bool) (a b : Term d) : Form d
  | pred {d : Nat} (pos : Bool) (a : Term d) : Form d
  | bin {d : Nat} (conj : Bool) (a b : Form d) : Form d
  | quant {d : Nat} (all : Bool) (a : Form (d+1)) : Form d

def dual : {d : Nat} → Form d → Form d
  | _, .eq s a b => .eq (!s) a b
  | _, .pred s a => .pred (!s) a
  | _, .bin s a b => .bin (!s) (dual a) (dual b)
  | _, .quant s a => .quant (!s) (dual a)

def rank : {d : Nat} → Form d → Nat
  | _, .eq .. | _, .pred .. => 0
  | _, .bin _ a b => max (rank a) (rank b) + 1
  | _, .quant _ a => rank a + 1

def subForm : {d e : Nat} → (Fin d → Term e) → Form d → Form e
  | _, _, σ, .eq s a b => .eq s (subTerm σ a) (subTerm σ b)
  | _, _, σ, .pred s a => .pred s (subTerm σ a)
  | _, _, σ, .bin s a b => .bin s (subForm σ a) (subForm σ b)
  | _, _, σ, .quant s a => .quant s (subForm (liftSub σ) a)

abbrev Closed := Form 0
def inst (a : Form 1) (n : Nat) : Closed := subForm (fun _ => .inl n) a

def evalOp : {k : Nat} → Op k → (Fin k → Term d) → Term d
  | _, .zero, _ => .inl 0
  | _, .succ, f => next (f 0)
  | _, .add, f => binary .add (f 0) (f 1)
  | _, .mul, f => binary .mul (f 0) (f 1)

def normTerm (ρ : Nat → Term d) : Tm [1] → Term d
  | .var i => ρ i
  | .func op ts => evalOp op fun i => normTerm ρ (ts i)

def bindName (ρ : Nat → Term d) (x : Nat) (y : Nat) : Term (d+1) :=
  if y = x then .inr (.var 0) else shift (ρ y)

def argIndex {k : Nat} (r : Letter [1] k) : Fin k :=
  ⟨0, by rw [← r.property, @Subsingleton.elim (Fin 1) _ r.val 0]; exact Nat.zero_lt_succ 0⟩

def nnf : {d : Nat} → (Nat → Term d) → Fm [1] → Form d
  | _, ρ, .atom r ts => .pred true (normTerm ρ (ts (argIndex r)))
  | _, ρ, .equal a b => .eq true (normTerm ρ a) (normTerm ρ b)
  | _, ρ, .neg a => dual (nnf ρ a)
  | _, ρ, .imp a b => .bin false (dual (nnf ρ a)) (nnf ρ b)
  | _, ρ, .all x a => .quant true (nnf (bindName ρ x) a)

def normalize (ρ : Nat → Nat) (a : Fm [1]) : Closed :=
  nnf (fun i => .inl (ρ i)) a

abbrev Sequent := Finset Closed

def atomX (s : Bool) (n : Nat) : Closed := .pred s (.inl n)

def Initial (Γ : Sequent) : Prop :=
  (∃ (s : Bool) (m n : Nat), Form.eq s (.inl m) (.inl n) ∈ Γ ∧
    (s = true ↔ m = n)) ∨
  ∃ n, atomX true n ∈ Γ ∧ atomX false n ∈ Γ

inductive Components : Bool → Closed → (I : Type) → (I → Closed) → Prop where
  | bin (s : Bool) (a b : Closed) :
      Components s (.bin s a b) (Fin 2) (fun i => if i.val = 0 then a else b)
  | quant (s : Bool) (a : Form 1) :
      Components s (.quant s a) Nat (inst a)

structure Progression where
  domain : Set Nat
  before : Nat → Nat → Prop

def Preds (p : Progression) (n : Nat) := {m : Nat // m ∈ p.domain ∧ p.before m n}

open scoped Classical

/-- Γ is the full conclusion, including any principal formula.
The height assignment for an empty family is the empty function. -/
inductive Deriv (P : Option Progression) (r : Nat) : Ordinal.{u} → Sequent → Prop where
  | initial {α Γ} (h : Initial Γ) : Deriv P r α Γ
  | conj {α Γ C I f} (h : C ∈ Γ) (c : Components true C I f)
      (β : I → Ordinal.{u}) (lt : ∀ i, β i < α)
      (prem : ∀ i, Deriv P r (β i) (insert (f i) Γ)) : Deriv P r α Γ
  | disj {α Γ C I f β} (h : C ∈ Γ) (c : Components false C I f)
      (j : I) (lt : β < α) (prem : Deriv P r β (insert (f j) Γ)) : Deriv P r α Γ
  | cut {α Γ β γ} (a : Closed) (low : rank a < r) (l : β < α) (k : γ < α)
      (pos : Deriv P r β (insert a Γ)) (neg : Deriv P r γ (insert (dual a) Γ)) :
      Deriv P r α Γ
  | prog {α Γ p n} (useP : P = some p) (hn : n ∈ p.domain) (h : atomX true n ∈ Γ)
      (β : Preds p n → Ordinal.{u}) (lt : ∀ m, β m < α)
      (prem : ∀ m, Deriv P r (β m) (insert (atomX true m.val) Γ)) : Deriv P r α Γ

namespace Expected
def OpenTermType := Nat → Type
def TermType := Nat → Type
def nextType := {d : Nat} → Term d → Term d
def binaryType := {d : Nat} → Op 2 → Term d → Term d → Term d
def subOpenType := {d e : Nat} → (Fin d → Term e) → OpenTerm d → Term e
def subTermType := {d e : Nat} → (Fin d → Term e) → Term d → Term e
def shiftType := {d : Nat} → Term d → Term (d+1)
def liftSubType := {d e : Nat} → (Fin d → Term e) → Fin (d+1) → Term (e+1)
def FormType := Nat → Type
def dualType := {d : Nat} → Form d → Form d
def rankType := {d : Nat} → Form d → Nat
def subFormType := {d e : Nat} → (Fin d → Term e) → Form d → Form e
def ClosedType := Type
def instType := Form 1 → Nat → Closed
def evalOpType := {d k : Nat} → Op k → (Fin k → Term d) → Term d
def normTermType := {d : Nat} → (Nat → Term d) → Tm [1] → Term d
def bindNameType := {d : Nat} → (Nat → Term d) → Nat → Nat → Term (d+1)
def argIndexType := {k : Nat} → Letter [1] k → Fin k
def nnfType := {d : Nat} → (Nat → Term d) → Fm [1] → Form d
def normalizeType := (Nat → Nat) → Fm [1] → Closed
def SequentType := Type
def atomXType := Bool → Nat → Closed
def InitialType := Sequent → Prop
def ComponentsType := Bool → Closed → (I : Type) → (I → Closed) → Prop
def ProgressionType := Type
def PredsType := Progression → Nat → Type
def DerivType := Option Progression → Nat → Ordinal.{u} → Sequent → Prop
def OpenTermValue := OpenTerm
def FormValue := Form
def ComponentsValue := Components
def ProgressionValue := Progression
def DerivValue := Deriv.{u}
end Expected
end PC2D1.FND04.OmegaCalc
