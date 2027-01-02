import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

/-! FND04 C04. A one-sort de Bruijn presentation of the binding trees.
Contexts and lists of actuals run newest first. A declaration is written
in its tail context. Each scope adds one nearest slot. -/
namespace PC2D1.FND04.TheoryT

inductive Head where
  | pi | sigma | tree | lam | app | pair | fst | snd | ident | refl | based
  | void | unit | star | plus | left | right | nat | zero | succ
  | abort | unitRec | cases | natRec | sup | treeRec
  | univ | el | cVoid | cUnit | cNat | cPlus | cPi | cSigma | cTree | cId
  | extra (symbol : Nat)
  deriving DecidableEq

inductive Expr where
  | var (index : Nat)
  | atom (h : Head)
  | join (op arg : Expr)
  | scope (body : Expr)
  deriving DecidableEq

abbrev Ctx := List Expr
open Expr

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Nat → Nat) : Expr → Expr
  | var i => var (ρ i)
  | atom h => atom h
  | join t u => join (rename ρ t) (rename ρ u)
  | scope t => scope (rename (liftRen ρ) t)

def up (n : Nat) := rename (· + n)
def under (k n : Nat) := rename (Nat.repeat liftRen k (· + n))

def liftSub (σ : Nat → Expr) : Nat → Expr
  | 0 => var 0
  | i+1 => up 1 (σ i)

def subst (σ : Nat → Expr) : Expr → Expr
  | var i => σ i
  | atom h => atom h
  | join t u => join (subst σ t) (subst σ u)
  | scope t => scope (subst (liftSub σ) t)

/-- Replace the nearest slots and insert k fresh slots before the tail. -/
def env (k : Nat) : List Expr → Nat → Expr
  | [], i => var (i+k)
  | a :: _, 0 => a
  | _ :: as, i+1 => env k as i

def inst (t : Expr) (args : List Expr) := subst (env 0 args) t
def atNew (k : Nat) (t a : Expr) := subst (env k [a]) t

namespace Syntax
def pi (A B : Expr) := join (join (atom .pi) A) (scope B)
def sigma (A B : Expr) := join (join (atom .sigma) A) (scope B)
def tree (A B : Expr) := join (join (atom .tree) A) (scope B)
def lam (A B b : Expr) := join (join (join (atom .lam) A) (scope B)) (scope b)
def app (A B f a : Expr) := join (join (join (join (atom .app) A) (scope B)) f) a
def pair (A B a b : Expr) := join (join (join (join (atom .pair) A) (scope B)) a) b
def fst (A B v : Expr) := join (join (join (atom .fst) A) (scope B)) v
def snd (A B v : Expr) := join (join (join (atom .snd) A) (scope B)) v
def ident (A a b : Expr) := join (join (join (atom .ident) A) a) b
def refl (A a : Expr) := join (join (atom .refl) A) a
def based (A a D d b q : Expr) := join (join (join (join (join (join (atom .based) A) a) (scope (scope D))) d) b) q
def void := atom .void
def unit := atom .unit
def nat := atom .nat
def univ := atom .univ
def star := atom .star
def plus (A B : Expr) := join (join (atom .plus) A) B
def left (A B a : Expr) := join (join (join (atom .left) A) B) a
def right (A B b : Expr) := join (join (join (atom .right) A) B) b
def zero := atom .zero
def succ (n : Expr) := join (atom .succ) n
def abort (D t : Expr) := join (join (atom .abort) (scope D)) t
def unitRec (D d t : Expr) := join (join (join (atom .unitRec) (scope D)) d) t
def cases (A B D l r t : Expr) := join (join (join (join (join (join (atom .cases) A) B) (scope D)) (scope l)) (scope r)) t
def natRec (D z s t : Expr) := join (join (join (join (atom .natRec) (scope D)) z) (scope (scope s))) t
def el (a : Expr) := join (atom .el) a
def cVoid := atom .cVoid
def cUnit := atom .cUnit
def cNat := atom .cNat
def cPlus (a b : Expr) := join (join (atom .cPlus) a) b
def cPi (a b : Expr) := join (join (atom .cPi) a) (scope b)
def cSigma (a b : Expr) := join (join (atom .cSigma) a) (scope b)
def cTree (a b : Expr) := join (join (atom .cTree) a) (scope b)
def cId (a u v : Expr) := join (join (join (atom .cId) a) u) v
def sup (A B a f : Expr) := join (join (join (join (atom .sup) A) (scope B)) a) f
def treeRec (A B D d w : Expr) := join (join (join (join (join (atom .treeRec) A) (scope B)) (scope D)) (scope (scope (scope d)))) w

def arr (A B : Expr) := pi A (up 1 B)

/-- In Γ,a,f,b evaluate f at b. -/
def ihType (A B D : Expr) :=
  pi (up 1 B) (atNew 3 D (app (up 2 B) (up 4 (tree A B)) (var 1) (var 0)))

def stepResult (A B D : Expr) :=
  atNew 3 D (sup (up 3 A) (under 1 3 B) (var 2) (var 1))

/-- In Γ the recursive argument at a constructor is a section over B(a). -/
def recursiveSection (A B D d a f : Expr) :=
  let C := inst B [a]
  let fb := app (up 1 C) (up 2 (tree A B)) (up 1 f) (var 0)
  lam C (atNew 1 D fb)
    (treeRec (up 1 A) (under 1 1 B) (under 1 1 D) (under 3 1 d) fb)
end Syntax
open Syntax

/-- A type argument has no classifier, a term has its required type.
The local telescope precedes the ambient context. -/
structure Arg where
  localCtx : Ctx
  expr : Expr
  classifier : Option Expr

inductive Form : Head → List Arg → Expr → Option Expr → Prop where
  | pi (A B : Expr) : Form .pi
      [⟨[], A, none⟩, ⟨[A], B, none⟩]
      (pi A B) (none)
  | sigma (A B : Expr) : Form .sigma
      [⟨[], A, none⟩, ⟨[A], B, none⟩]
      (sigma A B) (none)
  | tree (A B : Expr) : Form .tree
      [⟨[], A, none⟩, ⟨[A], B, none⟩]
      (tree A B) (none)
  | lam (A B b : Expr) : Form .lam
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[A], b, some (B)⟩]
      (lam A B b) (some (pi A B))
  | app (A B f a : Expr) : Form .app
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], f, some (pi A B)⟩, ⟨[], a, some (A)⟩]
      (app A B f a) (some (inst B [a]))
  | pair (A B a b : Expr) : Form .pair
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]
      (pair A B a b) (some (sigma A B))
  | fst (A B v : Expr) : Form .fst
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]
      (fst A B v) (some (A))
  | snd (A B v : Expr) : Form .snd
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]
      (snd A B v) (some (inst B [fst A B v]))
  | ident (A a b : Expr) : Form .ident
      [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (A)⟩]
      (ident A a b) (none)
  | refl (A a : Expr) : Form .refl
      [⟨[], A, none⟩, ⟨[], a, some (A)⟩]
      (refl A a) (some (ident A a a))
  | based (A a D d b q : Expr) : Form .based
      [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[ident (up 1 A) (up 1 a) (var 0), A], D, none⟩, ⟨[], d, some (inst D [refl A a, a])⟩, ⟨[], b, some (A)⟩, ⟨[], q, some (ident A a b)⟩]
      (based A a D d b q) (some (inst D [q, b]))
  | void : Form .void
      []
      (void) (none)
  | unit : Form .unit
      []
      (unit) (none)
  | nat : Form .nat
      []
      (nat) (none)
  | univ : Form .univ
      []
      (univ) (none)
  | star : Form .star
      []
      (star) (some (unit))
  | plus (A B : Expr) : Form .plus
      [⟨[], A, none⟩, ⟨[], B, none⟩]
      (plus A B) (none)
  | left (A B a : Expr) : Form .left
      [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[], a, some (A)⟩]
      (left A B a) (some (plus A B))
  | right (A B b : Expr) : Form .right
      [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[], b, some (B)⟩]
      (right A B b) (some (plus A B))
  | zero : Form .zero
      []
      (zero) (some (nat))
  | succ (n : Expr) : Form .succ
      [⟨[], n, some (nat)⟩]
      (succ n) (some (nat))
  | abort (D t : Expr) : Form .abort
      [⟨[void], D, none⟩, ⟨[], t, some (void)⟩]
      (abort D t) (some (inst D [t]))
  | unitRec (D d t : Expr) : Form .unitRec
      [⟨[unit], D, none⟩, ⟨[], d, some (inst D [star])⟩, ⟨[], t, some (unit)⟩]
      (unitRec D d t) (some (inst D [t]))
  | cases (A B D l r t : Expr) : Form .cases
      [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], t, some (plus A B)⟩]
      (cases A B D l r t) (some (inst D [t]))
  | natRec (D z s t : Expr) : Form .natRec
      [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩, ⟨[], t, some (nat)⟩]
      (natRec D z s t) (some (inst D [t]))
  | el (a : Expr) : Form .el
      [⟨[], a, some (univ)⟩]
      (el a) (none)
  | cVoid : Form .cVoid
      []
      (cVoid) (some (univ))
  | cUnit : Form .cUnit
      []
      (cUnit) (some (univ))
  | cNat : Form .cNat
      []
      (cNat) (some (univ))
  | cPlus (a b : Expr) : Form .cPlus
      [⟨[], a, some (univ)⟩, ⟨[], b, some (univ)⟩]
      (cPlus a b) (some (univ))
  | cPi (a b : Expr) : Form .cPi
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (cPi a b) (some (univ))
  | cSigma (a b : Expr) : Form .cSigma
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (cSigma a b) (some (univ))
  | cTree (a b : Expr) : Form .cTree
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (cTree a b) (some (univ))
  | cId (a u v : Expr) : Form .cId
      [⟨[], a, some (univ)⟩, ⟨[], u, some (el a)⟩, ⟨[], v, some (el a)⟩]
      (cId a u v) (some (univ))
  | sup (A B a f : Expr) : Form .sup
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], f, some (arr (inst B [a]) (tree A B))⟩]
      (sup A B a f) (some (tree A B))
  | treeRec (A B D d w : Expr) : Form .treeRec
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[tree A B], D, none⟩, ⟨[ihType A B D, arr B (up 1 (tree A B)), A], d, some (stepResult A B D)⟩, ⟨[], w, some (tree A B)⟩]
      (treeRec A B D d w) (some (inst D [w]))

inductive Law where
  | beta | eta | first | second | pairEta | basedRefl | atStar | left | right | atZero | atSucc | atSup | cVoid | cUnit | cNat | cPlus | cPi | cSigma | cTree | cId
  deriving DecidableEq

inductive Compute : Law → List Arg → Expr → Expr → Option Expr → Prop where
  | beta (A B b a : Expr) : Compute .beta
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[A], b, some (B)⟩, ⟨[], a, some (A)⟩]
      (app A B (lam A B b) a) (inst b [a]) (some (inst B [a]))
  | eta (A B f : Expr) : Compute .eta
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], f, some (pi A B)⟩]
      (lam A B (app (up 1 A) (under 1 1 B) (up 1 f) (var 0))) (f) (some (pi A B))
  | first (A B a b : Expr) : Compute .first
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]
      (fst A B (pair A B a b)) (a) (some (A))
  | second (A B a b : Expr) : Compute .second
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], a, some (A)⟩, ⟨[], b, some (inst B [a])⟩]
      (snd A B (pair A B a b)) (b) (some (inst B [a]))
  | pairEta (A B v : Expr) : Compute .pairEta
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[], v, some (sigma A B)⟩]
      (pair A B (fst A B v) (snd A B v)) (v) (some (sigma A B))
  | basedRefl (A a D d : Expr) : Compute .basedRefl
      [⟨[], A, none⟩, ⟨[], a, some (A)⟩, ⟨[ident (up 1 A) (up 1 a) (var 0), A], D, none⟩, ⟨[], d, some (inst D [refl A a, a])⟩]
      (based A a D d a (refl A a)) (d) (some (inst D [refl A a, a]))
  | atStar (D d : Expr) : Compute .atStar
      [⟨[unit], D, none⟩, ⟨[], d, some (inst D [star])⟩]
      (unitRec D d star) (d) (some (inst D [star]))
  | left (A B D l r a : Expr) : Compute .left
      [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], a, some (A)⟩]
      (cases A B D l r (left A B a)) (inst l [a]) (some (inst D [left A B a]))
  | right (A B D l r b : Expr) : Compute .right
      [⟨[], A, none⟩, ⟨[], B, none⟩, ⟨[plus A B], D, none⟩, ⟨[A], l, some (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))⟩, ⟨[B], r, some (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))⟩, ⟨[], b, some (B)⟩]
      (cases A B D l r (right A B b)) (inst r [b]) (some (inst D [right A B b]))
  | atZero (D z s : Expr) : Compute .atZero
      [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩]
      (natRec D z s zero) (z) (some (inst D [zero]))
  | atSucc (D z s n : Expr) : Compute .atSucc
      [⟨[nat], D, none⟩, ⟨[], z, some (inst D [zero])⟩, ⟨[D, nat], s, some (atNew 2 D (succ (var 1)))⟩, ⟨[], n, some (nat)⟩]
      (natRec D z s (succ n)) (inst s [natRec D z s n, n]) (some (inst D [succ n]))
  | atSup (A B D d a f : Expr) : Compute .atSup
      [⟨[], A, none⟩, ⟨[A], B, none⟩, ⟨[tree A B], D, none⟩, ⟨[ihType A B D, arr B (up 1 (tree A B)), A], d, some (stepResult A B D)⟩, ⟨[], a, some (A)⟩, ⟨[], f, some (arr (inst B [a]) (tree A B))⟩]
      (treeRec A B D d (sup A B a f)) (inst d [recursiveSection A B D d a f, f, a]) (some (inst D [sup A B a f]))
  | cVoid : Compute .cVoid
      []
      (el (cVoid)) (void) (none)
  | cUnit : Compute .cUnit
      []
      (el (cUnit)) (unit) (none)
  | cNat : Compute .cNat
      []
      (el (cNat)) (nat) (none)
  | cPlus (a b : Expr) : Compute .cPlus
      [⟨[], a, some (univ)⟩, ⟨[], b, some (univ)⟩]
      (el (cPlus a b)) (plus (el a) (el b)) (none)
  | cPi (a b : Expr) : Compute .cPi
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (el (cPi a b)) (pi (el a) (el b)) (none)
  | cSigma (a b : Expr) : Compute .cSigma
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (el (cSigma a b)) (sigma (el a) (el b)) (none)
  | cTree (a b : Expr) : Compute .cTree
      [⟨[], a, some (univ)⟩, ⟨[el a], b, some (univ)⟩]
      (el (cTree a b)) (tree (el a) (el b)) (none)
  | cId (a u v : Expr) : Compute .cId
      [⟨[], a, some (univ)⟩, ⟨[], u, some (el a)⟩, ⟨[], v, some (el a)⟩]
      (el (cId a u v)) (ident (el a) u v) (none)

inductive Judgment where
  | valid (Γ : Ctx)
  | has (Γ : Ctx) (e : Expr) (classifier : Option Expr)
  | equal (Γ : Ctx) (e e' : Expr) (classifier : Option Expr)

open Judgment
def ty (Γ : Ctx) (A : Expr) := has Γ A none
def tm (Γ : Ctx) (t A : Expr) := has Γ t (some A)
def tyEq (Γ : Ctx) (A B : Expr) := equal Γ A B none
def tmEq (Γ : Ctx) (t u A : Expr) := equal Γ t u (some A)

def Arg.check (Γ : Ctx) (a : Arg) :=
  has (a.localCtx ++ Γ) a.expr a.classifier

/-- Compare at the earlier (left) data, including the binder types.
Thus the right entry must also be usable at the converted classifier. -/
def Arg.compare (Γ : Ctx) (a b : Arg) :=
  equal (a.localCtx ++ Γ) a.expr b.expr a.classifier

structure Rules where
  formation : Head → Prop
  computation : Law → Prop
  extension : List Judgment → Judgment → Prop

def base : Rules where
  formation := fun _ => True
  computation := fun _ => True
  extension := fun _ _ => False

/-- The two tables Form and Compute are closed. New heads and new
equations require an explicit extension rule with finite premises. -/
inductive Deriv (R : Rules) : Judgment → Type where
  | empty : Deriv R (valid [])
  | extend {Γ A} : Deriv R (valid Γ) → Deriv R (ty Γ A) → Deriv R (valid (A :: Γ))
  | lookup {Γ i A} : Deriv R (valid Γ) → Γ[i]? = some A →
      Deriv R (tm Γ (var i) (up (i+1) A))
  | form {Γ h xs t C} : R.formation h → Form h xs t C → Deriv R (valid Γ) →
      ((i : Fin xs.length) → Deriv R (Arg.check Γ xs[i])) → Deriv R (has Γ t C)
  | reflexive {Γ t C} : Deriv R (has Γ t C) → Deriv R (equal Γ t t C)
  | symmetric {Γ t u C} : Deriv R (equal Γ t u C) → Deriv R (equal Γ u t C)
  | transitive {Γ t u v C} : Deriv R (equal Γ t u C) → Deriv R (equal Γ u v C) →
      Deriv R (equal Γ t v C)
  | convert {Γ t A B} : Deriv R (tm Γ t A) → Deriv R (tyEq Γ A B) → Deriv R (tm Γ t B)
  | convertEq {Γ t u A B} : Deriv R (tmEq Γ t u A) → Deriv R (tyEq Γ A B) →
      Deriv R (tmEq Γ t u B)
  | congr {Γ h xs ys t u C E} : R.formation h →
      Form h xs t C → Form h ys u E → xs.length = ys.length →
      Deriv R (valid Γ) →
      ((i : Fin xs.length) → Deriv R (Arg.check Γ xs[i])) →
      ((i : Fin ys.length) → Deriv R (Arg.check Γ ys[i])) →
      ((i : Fin (List.zipWith (Arg.compare Γ) xs ys).length) →
        Deriv R ((List.zipWith (Arg.compare Γ) xs ys)[i])) →
      Deriv R (equal Γ t u C)
  | compute {Γ h xs t u C} : R.computation h → Compute h xs t u C →
      Deriv R (valid Γ) →
      ((i : Fin xs.length) → Deriv R (Arg.check Γ xs[i])) →
      Deriv R (equal Γ t u C)
  | additional {ps : List Judgment} {j} : R.extension ps j →
      ((i : Fin ps.length) → Deriv R ps[i]) → Deriv R j

def Provable (R : Rules) (j : Judgment) := Nonempty (Deriv R j)
def T := Provable base

inductive TypedSub (R : Rules) (Δ : Ctx) : Ctx → List Expr → Prop where
  | nil : Provable R (valid Δ) → TypedSub R Δ [] []
  | cons {Γ σ A a} : TypedSub R Δ Γ σ → Provable R (ty Γ A) →
      Provable R (tm Δ a (inst A σ)) → TypedSub R Δ (A :: Γ) (a :: σ)

/-- Check each component at both original types, then compare at the
left instance, using successive conversion along the earlier equalities. -/
inductive EqualSub (R : Rules) (Δ : Ctx) : Ctx → List Expr → List Expr → Prop where
  | nil : Provable R (valid Δ) → EqualSub R Δ [] [] []
  | cons {Γ σ τ A a b} : EqualSub R Δ Γ σ τ → Provable R (ty Γ A) →
      Provable R (tm Δ a (inst A σ)) → Provable R (tm Δ b (inst A τ)) →
      Provable R (tmEq Δ a b (inst A σ)) →
      EqualSub R Δ (A :: Γ) (a :: σ) (b :: τ)

def identity (Γ : Ctx) := (List.range Γ.length).map var
def compose (σ τ : List Expr) := σ.map (fun t => inst t τ)
def extendSub (σ : List Expr) := var 0 :: σ.map (up 1)

/-- Derived dependent sum elimination by projection substitution.
The motive enters the typing via conversion by pair eta. -/
def splitPair (A B d v : Expr) := inst d [snd A B v, fst A B v]

/-- Realize the binary expression spine in the common pointer language.
The enclosing telescope supplies the ambient stack of term slots. -/
inductive Label where
  | head (h : Head)
  | spine
  | binder

def pointers : Expr → Binding.Ptr Unit Label
  | var i => .bound () i
  | atom h => .node () (.head h) (b := 0) (n := 0) (fun _ => ())
      (fun _ _ => false) Fin.elim0
  | join f a => .node () .spine (b := 0) (n := 2) (fun _ => ())
      (fun _ _ => false) (fun i => if i.val = 0 then pointers f else pointers a)
  | scope t => .node () .binder (b := 1) (n := 1) (fun _ => ())
      (fun _ _ => true) (fun _ => pointers t)

namespace Expected
def HeadValue := @Head
def HeadType := Type
def ExprValue := @Expr
def ExprType := Type
def CtxType := Type
def liftRenType := (Nat → Nat) → Nat → Nat
def renameType := (Nat → Nat) → Expr → Expr
def upType := Nat → Expr → Expr
def underType := Nat → Nat → Expr → Expr
def liftSubType := (Nat → Expr) → Nat → Expr
def substType := (Nat → Expr) → Expr → Expr
def envType := Nat → List Expr → Nat → Expr
def instType := Expr → List Expr → Expr
def atNewType := Nat → Expr → Expr → Expr
def Syntax_piType := Expr → Expr → Expr
def Syntax_sigmaType := Expr → Expr → Expr
def Syntax_treeType := Expr → Expr → Expr
def Syntax_lamType := Expr → Expr → Expr → Expr
def Syntax_appType := Expr → Expr → Expr → Expr → Expr
def Syntax_pairType := Expr → Expr → Expr → Expr → Expr
def Syntax_fstType := Expr → Expr → Expr → Expr
def Syntax_sndType := Expr → Expr → Expr → Expr
def Syntax_identType := Expr → Expr → Expr → Expr
def Syntax_reflType := Expr → Expr → Expr
def Syntax_basedType := Expr → Expr → Expr → Expr → Expr → Expr → Expr
def Syntax_voidType := Expr
def Syntax_unitType := Expr
def Syntax_natType := Expr
def Syntax_univType := Expr
def Syntax_starType := Expr
def Syntax_plusType := Expr → Expr → Expr
def Syntax_leftType := Expr → Expr → Expr → Expr
def Syntax_rightType := Expr → Expr → Expr → Expr
def Syntax_zeroType := Expr
def Syntax_succType := Expr → Expr
def Syntax_abortType := Expr → Expr → Expr
def Syntax_unitRecType := Expr → Expr → Expr → Expr
def Syntax_casesType := Expr → Expr → Expr → Expr → Expr → Expr → Expr
def Syntax_natRecType := Expr → Expr → Expr → Expr → Expr
def Syntax_elType := Expr → Expr
def Syntax_cVoidType := Expr
def Syntax_cUnitType := Expr
def Syntax_cNatType := Expr
def Syntax_cPlusType := Expr → Expr → Expr
def Syntax_cPiType := Expr → Expr → Expr
def Syntax_cSigmaType := Expr → Expr → Expr
def Syntax_cTreeType := Expr → Expr → Expr
def Syntax_cIdType := Expr → Expr → Expr → Expr
def Syntax_supType := Expr → Expr → Expr → Expr → Expr
def Syntax_treeRecType := Expr → Expr → Expr → Expr → Expr → Expr
def Syntax_arrType := Expr → Expr → Expr
def Syntax_ihTypeType := Expr → Expr → Expr → Expr
def Syntax_stepResultType := Expr → Expr → Expr → Expr
def Syntax_recursiveSectionType := Expr → Expr → Expr → Expr → Expr → Expr → Expr
def ArgValue := @Arg
def ArgType := Type
def FormValue := @Form
def FormType := Head → List Arg → Expr → Option Expr → Prop
def LawValue := @Law
def LawType := Type
def ComputeValue := @Compute
def ComputeType := Law → List Arg → Expr → Expr → Option Expr → Prop
def JudgmentValue := @Judgment
def JudgmentType := Type
def tyType := Ctx → Expr → Judgment
def tmType := Ctx → Expr → Expr → Judgment
def tyEqType := Ctx → Expr → Expr → Judgment
def tmEqType := Ctx → Expr → Expr → Expr → Judgment
def Arg_checkType := Ctx → Arg → Judgment
def Arg_compareType := Ctx → Arg → Arg → Judgment
def RulesValue := @Rules
def RulesType := Type
def baseType := Rules
def DerivValue := @Deriv
def DerivType := Rules → Judgment → Type
def ProvableType := Rules → Judgment → Prop
def TType := Judgment → Prop
def TypedSubValue := @TypedSub
def TypedSubType := Rules → Ctx → Ctx → List Expr → Prop
def EqualSubValue := @EqualSub
def EqualSubType := Rules → Ctx → Ctx → List Expr → List Expr → Prop
def identityType := Ctx → List Expr
def composeType := List Expr → List Expr → List Expr
def extendSubType := List Expr → List Expr
def splitPairType := Expr → Expr → Expr → Expr → Expr
def LabelValue := @Label
def LabelType := Type
def pointersType := Expr → Binding.Ptr Unit Label
end Expected
end PC2D1.FND04.TheoryT
