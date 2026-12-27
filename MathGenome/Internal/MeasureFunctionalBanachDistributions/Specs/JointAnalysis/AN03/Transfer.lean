import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_01
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace JointAnalysis.Loeb.Transfer
open Filter
universe u

/-- Variables indexed by their standard sort. A binder adds one fresh variable. -/
abbrev Context := Type u → Type (u+1)

inductive Extend (Γ : Context.{u}) (X : Type u) : Context.{u} where
  | here : Extend Γ X X
  | prev {Y : Type u} : Γ Y → Extend Γ X Y

variable {Γ : Context.{u}} {X Y : Type u} {U : Ultrafilter ℕ}

abbrev Env (Γ : Context.{u}) := ∀ X, Γ X → X
abbrev StarEnv (U : Ultrafilter ℕ) (Γ : Context.{u}) := ∀ X, Γ X → Star U X

def push (e : Env Γ) (x : X) : Env (Extend Γ X)
  | _, .here => x
  | _, .prev v => e _ v

def pushStar (e : StarEnv U Γ) (x : Star U X) : StarEnv U (Extend Γ X)
  | _, .here => x
  | _, .prev v => e _ v

def liftEnv (U : Ultrafilter ℕ) (e : ℕ → Env Γ) : StarEnv U Γ :=
  fun X v => starMk U (fun i => e i X v)

/-- Function symbols of any finite arity may be curried. Function-valued
variables permit internal functions as parameters in the same syntax. -/
inductive Term (Γ : Context.{u}) : Type u → Type (u+1) where
  | var {X : Type u} : Γ X → Term Γ X
  | const {X : Type u} : X → Term Γ X
  | app {X Y : Type u} : Term Γ (X → Y) → Term Γ X → Term Γ Y

def Term.eval (e : Env Γ) : {X : Type u} → Term Γ X → X
  | _, .var v => e _ v
  | _, .const x => x
  | _, .app f t => f.eval e (t.eval e)

def Term.evalStar (e : StarEnv U Γ) : {X : Type u} → Term Γ X → Star U X
  | _, .var v => e _ v
  | _, .const x => standard U x
  | _, .app f t => evalFun (f.evalStar e) (t.evalStar e)

/-- Relations of arbitrary finite arity can act on tuple terms, built
using curried Prod.mk. Negation, conjunction and existence form a basis. -/
inductive Formula : Context.{u} → Type (u+2) where
  | eq {Γ : Context.{u}} {X : Type u} : Term Γ X → Term Γ X → Formula Γ
  | rel {Γ : Context.{u}} {X : Type u} : (X → Prop) → Term Γ X → Formula Γ
  | mem {Γ : Context.{u}} {X : Type u} : Term Γ X → Term Γ (Set X) → Formula Γ
  | neg {Γ : Context.{u}} : Formula Γ → Formula Γ
  | conj {Γ : Context.{u}} : Formula Γ → Formula Γ → Formula Γ
  | ex {Γ : Context.{u}} (X : Type u) [Nonempty X] : Formula (Extend Γ X) → Formula Γ

def Formula.eval : {Γ : Context.{u}} → Formula Γ → Env Γ → Prop
  | _, .eq s t, e => s.eval e = t.eval e
  | _, .rel r t, e => r (t.eval e)
  | _, .mem t a, e => t.eval e ∈ a.eval e
  | _, .neg p, e => ¬ p.eval e
  | _, .conj p q, e => p.eval e ∧ q.eval e
  | _, @Formula.ex _ X _ p, e => ∃ x : X, p.eval (push e x)

def Formula.evalStar {U : Ultrafilter ℕ} :
    {Γ : Context.{u}} → Formula Γ → StarEnv U Γ → Prop
  | _, .eq s t, e => s.evalStar e = t.evalStar e
  | _, .rel r t, e => Germ.LiftPred r (t.evalStar e)
  | _, .mem t a, e => t.evalStar e ∈ realize (a.evalStar e)
  | _, .neg p, e => ¬ p.evalStar e
  | _, .conj p q, e => p.evalStar e ∧ q.evalStar e
  | _, @Formula.ex _ X _ p, e => ∃ x : Star U X, p.evalStar (pushStar e x)

def listSum [AddMonoid X] (l : Star U (List X)) : Star U X :=
  evalFun (standard U (fun xs : List X => xs.sum)) l

namespace Expected

def termTransfer : Prop := ∀ (U : Ultrafilter ℕ) {Γ : Context.{u}} {X : Type u}
    (t : Term Γ X) (e : ℕ → Env Γ),
    t.evalStar (liftEnv U e) = starMk U (fun i => t.eval (e i))

def los : Prop := ∀ (U : Ultrafilter ℕ) {Γ : Context.{u}} (p : Formula Γ) (e : ℕ → Env Γ),
    p.evalStar (liftEnv U e) ↔ Large U (fun i => p.eval (e i))

def guarded : Prop := ∀ (U : Ultrafilter ℕ) {Γ : Context.{u}} {X : Type u} [Nonempty X]
    (p : Formula (Extend Γ X)) (e : ℕ → Env Γ) (A : ℕ → Set X),
    ((∃ x ∈ realize (starMk U A), p.evalStar (pushStar (liftEnv U e) x)) ↔
      Large U (fun i => ∃ x ∈ A i, p.eval (push (e i) x))) ∧
    ((∀ x ∈ realize (starMk U A), p.evalStar (pushStar (liftEnv U e) x)) ↔
      Large U (fun i => ∀ x ∈ A i, p.eval (push (e i) x)))

def sumTransfer : Prop := ∀ (U : Ultrafilter ℕ) {X : Type u} [AddMonoid X] (l : ℕ → List X),
    listSum (starMk U l) = starMk U (fun i => (l i).sum)

end Expected
end JointAnalysis.Loeb.Transfer
