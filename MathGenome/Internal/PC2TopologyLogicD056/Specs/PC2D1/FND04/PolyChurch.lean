import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Poly
import Mathlib.Logic.Relation

namespace PC2D1.FND04.Poly
open Relation
universe u
variable {O : Type u} {n m k l : Nat}

/-- Extend a map by a value for the innermost binder. -/
def extendName {D : Type u} (a : D) (f : Name n → D) : Name (n+1) → D
  | .free x => f (.free x)
  | .bound i => Fin.cases a (fun j => f (.bound j)) i

def upTy (f : Name n → TypeTree O k) :=
  extendName (TypeTree.var (.bound 0)) (fun i => (f i).rename Name.shift)
def upTm (g : Name m → TermTree O k l) :=
  extendName (TermTree.var (.bound 0)) (fun i => (g i).rename id Name.shift)
def underType (g : Name m → TermTree O k l) :=
  fun i => (g i).rename Name.shift id

def TypeTree.bind {n k : Nat} (f : Name n → TypeTree O k) : TypeTree O n → TypeTree O k
  | .atom a => .atom a
  | .var i => f i
  | .arr a b => .arr (a.bind f) (b.bind f)
  | .all a => .all (a.bind (upTy f))

def TermTree.bind {n m k l : Nat} (f : Name n → TypeTree O k)
    (g : Name m → TermTree O k l) : TermTree O n m → TermTree O k l
  | .var i => g i
  | .lam a b => .lam (a.bind f) (b.bind f (upTm g))
  | .app a b => .app (a.bind f g) (b.bind f g)
  | .tabs b => .tabs (b.bind (upTy f) (underType g))
  | .tapp b a => .tapp (b.bind f g) (a.bind f)

def instTm (b : TermTree O n (m+1)) (a : TermTree O n m) :=
  b.bind TypeTree.var (extendName a TermTree.var)
def instTy (b : TermTree O (n+1) m) (a : TypeTree O n) :=
  b.bind (extendName a TypeTree.var) TermTree.var

inductive Parallel : {n m : Nat} → TermTree O n m → TermTree O n m → Prop where
  | var {n m : Nat} (i : Name m) : Parallel (n := n) (.var i) (.var i)
  | lam {n m : Nat} (A : TypeTree O n) {b c : TermTree O n (m+1)} :
      Parallel b c → Parallel (.lam A b) (.lam A c)
  | app {n m : Nat} {a b c d : TermTree O n m} :
      Parallel a b → Parallel c d → Parallel (.app a c) (.app b d)
  | tabs {n m : Nat} {b c : TermTree O (n+1) m} : Parallel b c → Parallel (.tabs b) (.tabs c)
  | tapp {n m : Nat} (A : TypeTree O n) {b c : TermTree O n m} :
      Parallel b c → Parallel (.tapp b A) (.tapp c A)
  | beta {n m : Nat} (A : TypeTree O n) {b c : TermTree O n (m+1)} {a d : TermTree O n m} :
      Parallel b c → Parallel a d → Parallel (.app (.lam A b) a) (instTm c d)
  | typeBeta {n m : Nat} (A : TypeTree O n) {b c : TermTree O (n+1) m} :
      Parallel b c → Parallel (.tapp (.tabs b) A) (instTy c A)

def develop {n m : Nat} : TermTree O n m → TermTree O n m
  | .var i => .var i
  | .lam A b => .lam A (develop b)
  | .tabs b => .tabs (develop b)
  | .app (.lam _ b) a => instTm (develop b) (develop a)
  | .app b a => .app (develop b) (develop a)
  | .tapp (.tabs b) A => instTy (develop b) A
  | .tapp b A => .tapp (develop b) A

def TermTree.FreeTm (x : Nat) {n m : Nat} : TermTree O n m → Prop
  | .var i => i = .free x
  | .lam _ b | .tabs b | .tapp b _ => b.FreeTm x
  | .app a b => a.FreeTm x ∨ b.FreeTm x

def SimpleParallel (a b : Tm O) := a.Simple ∧ b.Simple ∧ Parallel a b

namespace ChurchExpected
def ParallelValue := @PC2D1.FND04.Poly.Parallel
def ParallelType := {O : Type u} → {n m : Nat} → TermTree O n m → TermTree O n m → Prop
def developType := {O : Type u} → {n m : Nat} → TermTree O n m → TermTree O n m
def SimpleParallelType := {O : Type u} → Tm O → Tm O → Prop
def reflexivity : Prop := ∀ {O : Type u} (a : Tm O), Parallel a a
def stepParallel : Prop := ∀ {O : Type u} {a b : Tm O}, Step a b → Parallel a b
def simple_substitution : Prop := ∀ {O : Type u} {a b : Tm O} (θ : Nat → Ty O) (σ τ : Nat → Tm O),
  SimpleParallel a b → (∀ X, (θ X).Simple) → (∀ x, a.FreeTm x → SimpleParallel (σ x) (τ x)) →
  SimpleParallel (a.subst θ σ) (b.subst θ τ)
def substitution : Prop := ∀ {O : Type u} {a b : Tm O} (θ : Nat → Ty O) (σ τ : Nat → Tm O),
  Parallel a b → (∀ x, a.FreeTm x → Parallel (σ x) (τ x)) →
  Parallel (a.subst θ σ) (b.subst θ τ)
def triangle : Prop := ∀ {O : Type u} {a b : Tm O}, Parallel a b → Parallel b (develop a)
def diamond : Prop := ∀ {O : Type u} {a b c : Tm O}, Parallel a b → Parallel a c → Join Parallel b c
def coincidence : Prop := ∀ {O : Type u} {a b : Tm O}, ReflTransGen Parallel a b ↔ ReflTransGen Step a b
def confluence : Prop := ∀ {O : Type u} {a b c : Tm O}, ReflTransGen Step a b →
  ReflTransGen Step a c → Join (ReflTransGen Step) b c
def churchRosser : Prop := ∀ {O : Type u} {a b : Tm O}, EqvGen Step a b ↔ Join (ReflTransGen Step) a b
def normalUnique : Prop := ∀ {O : Type u} {a b : Tm O}, EqvGen Step a b →
  (∀ c, ¬ Step a c) → (∀ c, ¬ Step b c) → a = b
def preservesSimple : Prop := ∀ {O : Type u} {a b : Tm O}, Parallel a b → a.Simple → b.Simple
def simple_triangle : Prop := ∀ {O : Type u} {a b : Tm O}, SimpleParallel a b → SimpleParallel b (develop a)
def simple_diamond : Prop := ∀ {O : Type u} {a b c : Tm O}, SimpleParallel a b → SimpleParallel a c → Join SimpleParallel b c
def simple_coincidence : Prop := ∀ {O : Type u} {a b : Tm O}, ReflTransGen SimpleParallel a b ↔ ReflTransGen SimpleStep a b
def simple_confluence : Prop := ∀ {O : Type u} {a b c : Tm O}, ReflTransGen SimpleStep a b →
  ReflTransGen SimpleStep a c → Join (ReflTransGen SimpleStep) b c
def simple_churchRosser : Prop := ∀ {O : Type u} {a b : Tm O}, EqvGen SimpleStep a b ↔ Join (ReflTransGen SimpleStep) a b
def simple_normalUnique : Prop := ∀ {O : Type u} {a b : Tm O}, EqvGen SimpleStep a b →
  (∀ c, ¬ SimpleStep a c) → (∀ c, ¬ SimpleStep b c) → a = b
end ChurchExpected
end PC2D1.FND04.Poly
