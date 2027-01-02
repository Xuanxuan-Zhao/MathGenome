import Mathlib.ModelTheory.Semantics

/-! FND-04 C01 and C03. A language has arbitrary sets of symbols at
each finite arity, including zero. Equality is logical and separate
from all the relation letters. Binders retain names for proof coding. -/
namespace PC2D1.FND04.FOL
open FirstOrder FirstOrder.Language
universe u v w
abbrev Term (L : Language.{u,v}) := L.Term Nat

inductive Formula (L : Language.{u,v}) (e : Bool) where
  | atom {n : Nat} (r : L.Relations n) (ts : Fin n → Term L)
  | equal (enabled : e = true) (t s : Term L)
  | bot
  | conj (a b : Formula L e)
  | disj (a b : Formula L e)
  | imp (a b : Formula L e)
  | all (x : Nat) (a : Formula L e)
  | ex (x : Nat) (a : Formula L e)

abbrev Pure (L : Language.{u,v}) := Formula L false
abbrev WithEq (L : Language.{u,v}) := Formula L true

variable {L : Language.{u,v}} {e : Bool}

def single (x : Nat) (t : Term L) : Nat → Term L :=
  Function.update FirstOrder.Language.Term.var x t

namespace Formula

def neg (a : Formula L e) := a.imp .bot
def top : Formula L e := neg .bot

def rank : Formula L e → Nat
  | .atom .. | .equal .. | .bot => 0
  | .conj a b | .disj a b | .imp a b => a.rank + b.rank + 1
  | .all _ a | .ex _ a => a.rank + 1

def fv : Formula L e → Finset Nat
  | .atom _ ts => Finset.univ.biUnion fun i => (ts i).varFinset
  | .equal _ t s => t.varFinset ∪ s.varFinset
  | .bot => ∅
  | .conj a b | .disj a b | .imp a b => a.fv ∪ b.fv
  | .all x a | .ex x a => a.fv.erase x

/-- Only the images of names free outside this binder matter.
Keep the old name whenever it cannot capture an inserted leaf. -/
def binderName (a : Formula L e) (x : Nat) (σ : Nat → Term L) : Nat :=
  let used := (a.fv.erase x).biUnion fun y => (σ y).varFinset
  if x ∈ used then used.sup id + 1 else x

/-- The update simultaneously shadows the old assignment and renames
the occurrences bound here. Inner binders repeat the capture check. -/
def subst : Formula L e → (Nat → Term L) → Formula L e
  | .atom r ts, σ => .atom r fun i => (ts i).subst σ
  | .equal h t s, σ => .equal h (t.subst σ) (s.subst σ)
  | .bot, _ => .bot
  | .conj a b, σ => .conj (a.subst σ) (b.subst σ)
  | .disj a b, σ => .disj (a.subst σ) (b.subst σ)
  | .imp a b, σ => .imp (a.subst σ) (b.subst σ)
  | .all x a, σ =>
    let y := a.binderName x σ
    .all y (a.subst (Function.update σ x (.var y)))
  | .ex x a, σ =>
    let y := a.binderName x σ
    .ex y (a.subst (Function.update σ x (.var y)))

def inst (a : Formula L e) (x : Nat) (t : Term L) := a.subst (single x t)

/-- Even numbers tag free names, odd numbers tag nearest binder distances.
The output is used only as a tree code, never for evaluation. -/
def leafCode (stack : List Nat) (x : Nat) : Nat :=
  if x ∈ stack then 2 * stack.idxOf x + 1 else 2 * x

def alphaCode : Formula L e → List Nat → Formula L e
  | .atom r ts, Γ => .atom r fun i => (ts i).relabel (leafCode Γ)
  | .equal h t s, Γ => .equal h (t.relabel (leafCode Γ)) (s.relabel (leafCode Γ))
  | .bot, _ => .bot
  | .conj a b, Γ => .conj (a.alphaCode Γ) (b.alphaCode Γ)
  | .disj a b, Γ => .disj (a.alphaCode Γ) (b.alphaCode Γ)
  | .imp a b, Γ => .imp (a.alphaCode Γ) (b.alphaCode Γ)
  | .all x a, Γ => .all 0 (a.alphaCode (x :: Γ))
  | .ex x a, Γ => .ex 0 (a.alphaCode (x :: Γ))

def Alpha (a b : Formula L e) := a.alphaCode [] = b.alphaCode []

def Realize {M : Type w} [L.Structure M] [Nonempty M] :
    Formula L e → (Nat → M) → Prop
  | .atom r ts, ρ => Structure.RelMap r fun i => (ts i).realize ρ
  | .equal _ t s, ρ => t.realize ρ = s.realize ρ
  | .bot, _ => False
  | .conj a b, ρ => a.Realize ρ ∧ b.Realize ρ
  | .disj a b, ρ => a.Realize ρ ∨ b.Realize ρ
  | .imp a b, ρ => a.Realize ρ → b.Realize ρ
  | .all x a, ρ => ∀ m : M, a.Realize (Function.update ρ x m)
  | .ex x a, ρ => ∃ m : M, a.Realize (Function.update ρ x m)

end Formula

inductive Sign where
  | pos | neg
  deriving DecidableEq

def Sign.flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

/-- Root sign first. A path may stop at any node. Only a quantifier
step instantiates, so free parameters at the root are held fixed. -/
inductive SignedInstance : Sign → Formula L e → Sign → Formula L e → Prop where
  | root {s a} : SignedInstance s a s a
  | alpha {s a t b c} : SignedInstance s a t b → b.Alpha c → SignedInstance s a t c
  | conjL {s a t b c} : SignedInstance s a t (.conj b c) → SignedInstance s a t b
  | conjR {s a t b c} : SignedInstance s a t (.conj b c) → SignedInstance s a t c
  | disjL {s a t b c} : SignedInstance s a t (.disj b c) → SignedInstance s a t b
  | disjR {s a t b c} : SignedInstance s a t (.disj b c) → SignedInstance s a t c
  | impL {s a t b c} : SignedInstance s a t (.imp b c) → SignedInstance s a t.flip b
  | impR {s a t b c} : SignedInstance s a t (.imp b c) → SignedInstance s a t c
  | all {s a t x b} (r : Term L) :
      SignedInstance s a t (.all x b) → SignedInstance s a t (b.inst x r)
  | ex {s a t x b} (r : Term L) :
      SignedInstance s a t (.ex x b) → SignedInstance s a t (b.inst x r)

def evalTerm {M : Type w} [L.Structure M] [Nonempty M] (t : Term L) (ρ : Nat → M) :=
  t.realize ρ

def substTerm (t : Term L) (σ : Nat → Term L) := t.subst σ

namespace Expected
def TermType := Language.{u,v} → Type u
def TermValue := @PC2D1.FND04.FOL.Term
def FormulaType := Language.{u,v} → Bool → Type (max u v)
def FormulaValue := @PC2D1.FND04.FOL.Formula
def PureType := Language.{u,v} → Type (max u v)
def PureValue := @PC2D1.FND04.FOL.Pure
def WithEqType := Language.{u,v} → Type (max u v)
def WithEqValue := @PC2D1.FND04.FOL.WithEq
def singleType := {L : Language.{u,v}} → Nat → Term L → Nat → Term L
def Formula_negType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Formula L e
def Formula_topType := {L : Language.{u,v}} → {e : Bool} → Formula L e
def Formula_rankType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Nat
def Formula_fvType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Finset Nat
def Formula_binderNameType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Nat → (Nat → Term L) → Nat
def Formula_substType := {L : Language.{u,v}} → {e : Bool} → Formula L e → (Nat → Term L) → Formula L e
def Formula_instType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Nat → Term L → Formula L e
def Formula_alphaCodeType := {L : Language.{u,v}} → {e : Bool} → Formula L e → List Nat → Formula L e
def Formula_AlphaType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Formula L e → Prop
def Formula_RealizeType := {L : Language.{u,v}} → {e : Bool} → {M : Type w} → [L.Structure M] → [Nonempty M] → Formula L e → (Nat → M) → Prop
def SignType := Type
def SignValue := @PC2D1.FND04.FOL.Sign
def Sign_flipType := Sign → Sign
def SignedInstanceType := {L : Language.{u,v}} → {e : Bool} → Sign → Formula L e → Sign → Formula L e → Prop
def SignedInstanceValue := @PC2D1.FND04.FOL.SignedInstance
def evalTermType := {L : Language.{u,v}} → {M : Type w} → [L.Structure M] → [Nonempty M] → Term L → (Nat → M) → M
def substTermType := {L : Language.{u,v}} → Term L → (Nat → Term L) → Term L
end Expected
end PC2D1.FND04.FOL
