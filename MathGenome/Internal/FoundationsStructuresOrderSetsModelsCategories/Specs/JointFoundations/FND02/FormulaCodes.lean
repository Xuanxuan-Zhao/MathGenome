import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_01
import Mathlib.Computability.Primrec.List

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Codes
open Core Omega

/-- Free names on the left, bound levels on the right. -/
abbrev Var := ℕ ⊕ ℕ

inductive Tree where
  | bot
  | equal (a b : Var)
  | mem (a b : Var)
  | unary (a : Var)
  | imp (p q : Tree)
  | all (p : Tree)

def term {α : Type} {n} (f : α → ℕ) : L.Term (α ⊕ Fin n) → Var
  | .var x => Sum.map f Fin.val x
  | .func g _ => nomatch g

def tree {α : Type} (f : α → ℕ) : ∀ {n}, L.BoundedFormula α n → Tree
  | _, .falsum => .bot
  | _, .equal a b => .equal (term f a) (term f b)
  | _, .rel r ts => .mem (term f (ts (Fin.cast r.down.symm 0)))
      (term f (ts (Fin.cast r.down.symm 1)))
  | _, .imp p q => .imp (tree f p) (tree f q)
  | _, .all p => .all (tree f p)

def varCode : Var → ℕ
  | .inl i => Nat.pair 0 i
  | .inr i => Nat.pair (i+1) 0

def node (t x y : ℕ) := Nat.succ (Nat.pair t (Nat.pair x y))

def code : Tree → ℕ
  | .bot => 0
  | .equal a b => node 0 (varCode a) (varCode b)
  | .mem a b => node 1 (varCode a) (varCode b)
  | .unary a => node 2 (varCode a) 0
  | .imp p q => node 3 (code p) (code q)
  | .all p => node 4 (code p) 0

/-- For sections, slot zero is the section variable and slots 1 through k
are parameters, including unused ones. -/
def sectionCode (k : ℕ) (p : Tree) := Nat.pair k (code p)

inductive Test where
  | malformed | usesUnary | levels | width | depth | occurs | subst | bind
  deriving DecidableEq

def rename (bind : Bool) (i j : ℕ) : Var → Var
  | .inl x => if x = i then (if bind then .inr 0 else .inl j) else .inl x
  | .inr x => .inr (if bind then x+1 else x)

def mapVars (f : Var → Var) : Tree → Tree
  | .bot => .bot
  | .equal a b => .equal (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .unary a => .unary (f a)
  | .imp p q => .imp (mapVars f p) (mapVars f q)
  | .all p => .all (mapVars f p)

def varStat (m : Test) (i : ℕ) : Var → ℕ
  | .inl x => match m with
    | .width => x+1
    | .occurs => if x = i then 1 else 0
    | _ => 0
  | .inr x => if m = .levels then x+1 else 0

def stat (m : Test) (i : ℕ) : Tree → ℕ
  | .bot => 0
  | .equal a b | .mem a b => max (varStat m i a) (varStat m i b)
  | .unary a => if m = .usesUnary then 1 else varStat m i a
  | .imp p q => if m = .depth then (max (stat m i p) (stat m i q)).succ
      else max (stat m i p) (stat m i q)
  | .all p => if m = .depth then (stat m i p).succ else
      if m = .levels then (stat m i p).pred else stat m i p

def result (m : Test) (i j : ℕ) (p : Tree) :=
  match m with
  | .subst => code (mapVars (rename false i j) p)
  | .bind => code (mapVars (rename true i j) p)
  | _ => stat m i p

structure Ops (N : Type w) where
  zero : N
  succ : N → N
  pred : N → N
  pair : N → N → N
  left : N → N
  right : N → N
  max : N → N → N
  sel : N → N → N → N → N

def natOps : Ops ℕ :=
  ⟨0,Nat.succ,Nat.pred,Nat.pair,fun x => x.unpair.1,fun x => x.unpair.2,
   max,fun a b x y => if a = b then x else y⟩

namespace Ops
variable {N : Type w} (A : Ops N)
def num (n : ℕ) : N := n.rec A.zero (fun _ => A.succ)
def mkNode (t x y : N) := A.succ (A.pair t (A.pair x y))
def tag (c : N) := A.left (A.pred c)
def xArg (c : N) := A.left (A.right (A.pred c))
def yArg (c : N) := A.right (A.right (A.pred c))

def variableStep (m : Test) (i j v : N) :=
  let a := A.left v
  let b := A.right v
  let z := A.zero
  let one := A.succ z
  match m with
  | .malformed => A.sel a z z (A.sel b z z one)
  | .levels => a
  | .width => A.sel a z (A.succ b) z
  | .occurs => A.sel a z (A.sel b i one z) z
  | .subst => A.sel a z (A.sel b i (A.pair z j) v) v
  | .bind => A.sel a z (A.sel b i (A.pair one z) v) (A.pair (A.succ a) z)
  | _ => z

/-- u and v are the already computed values at x and y. -/
def branch (m : Test) (i j t x y u v : N) :=
  let a := A.variableStep m i j x
  let b := A.variableStep m i j y
  let z := A.zero
  let one := A.succ z
  let atom := A.max a b
  let binary := A.max u v
  let pad := fun r => A.sel y z r one
  let choose := fun e r s d q =>
    A.sel t z e (A.sel t one r (A.sel t (A.num 2) s (A.sel t (A.num 3) d
      (A.sel t (A.num 4) q one))))
  match m with
  | .malformed => choose atom atom (pad a) binary (pad u)
  | .usesUnary => choose z z one binary u
  | .depth => choose z z z (A.succ binary) (A.succ u)
  | .levels => choose atom atom a binary (A.pred u)
  | .bind | .subst => choose (A.mkNode t a b) (A.mkNode t a b)
      (A.mkNode t a z) (A.mkNode t u v) (A.mkNode t u z)
  | _ => choose atom atom a binary u

def step (m : Test) (i j c u v : N) :=
  A.sel c A.zero A.zero (A.branch m i j (A.tag c) (A.xArg c) (A.yArg c) u v)
end Ops

def run (m : Test) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => natOps.step m i j (n+1) (run m i j n.unpair.2.unpair.1)
      (run m i j n.unpair.2.unpair.2)
termination_by c => c
decreasing_by
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

def valid (expanded : Bool) (n c : ℕ) :=
  run .malformed 0 0 c = 0 ∧ run .levels 0 0 c ≤ n ∧
  (expanded = true ∨ run .usesUnary 0 0 c = 0)

def fits (expanded : Bool) (n : ℕ) (p : Tree) :=
  stat .levels 0 p ≤ n ∧ (expanded = true ∨ stat .usesUnary 0 p = 0)

variable {M : Type w} (E : M → M → Prop) (o : M)
abbrev Num := {x : M // E x o}

structure Machine where
  ops : Ops (Num E o)
  compute : Test → Num E o → Num E o → Num E o → Num E o

inductive Instr where
  | pair | left | right | test (m : Test)

namespace Machine
variable {E o} (D : Machine E o)
def exec (s : Instr) (i j c : Num E o) :=
  match s with
  | .pair => D.ops.pair i j
  | .left => D.ops.left c
  | .right => D.ops.right c
  | .test m => D.compute m i j c

def accepts (b : Bool) (n c : Num E o) :=
  let z := D.ops.zero
  D.compute .malformed z z c = z ∧ ¬ E n.val (D.compute .levels z z c).val ∧
    (b = true ∨ D.compute .usesUnary z z c = z)

def sectionOK (b : Bool) (c : Num E o) :=
  let z := D.ops.zero
  D.accepts b z (D.ops.right c) ∧
    ¬ E (D.ops.succ (D.ops.left c)).val (D.compute .width z z (D.ops.right c)).val

structure Laws : Prop where
  empty : voidSet E D.ops.zero.val
  next : ∀ x : Num E o, nextSet E x.val (D.ops.succ x).val
  predZero : D.ops.pred D.ops.zero = D.ops.zero
  predSucc : ∀ x, D.ops.pred (D.ops.succ x) = x
  maximum : ∀ x y : Num E o, (E x.val y.val → D.ops.max x y = y) ∧ (¬ E x.val y.val → D.ops.max x y = x)
  select : ∀ x y a b, (x = y → D.ops.sel x y a b = a) ∧
    (x ≠ y → D.ops.sel x y a b = b)
  fst : ∀ x y, D.ops.left (D.ops.pair x y) = x
  snd : ∀ x y, D.ops.right (D.ops.pair x y) = y
  rebuild : ∀ c, D.ops.pair (D.ops.left c) (D.ops.right c) = c
  bounds : ∀ x y, ¬ E (D.ops.pair x y).val x.val ∧ ¬ E (D.ops.pair x y).val y.val
  standardPair : ∀ i j, D.ops.pair (D.ops.num i) (D.ops.num j) = D.ops.num (Nat.pair i j)
  recursion : ∀ m i j c, D.compute m i j c = D.ops.step m i j c
    (D.compute m i j (D.ops.xArg c)) (D.compute m i j (D.ops.yArg c))

def codeSets := ∀ b : Bool,
  (∀ n, ∃ S, ∀ x, E x S ↔ ∃ h : E x o, D.accepts b n ⟨x,h⟩) ∧
  ∃ S, ∀ x, E x S ↔ ∃ h : E x o, D.sectionOK b ⟨x,h⟩

def represents [Nonempty M] (P : Instr → TupleForm 5) :=
  ∀ s (i j c : Num E o) y, satisfies E (P s) ![o,i.val,j.val,c.val,y] ↔ y = (D.exec s i j c).val

end Machine
end JointFoundations.FND02.Codes

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def primitiveCodes_type : Prop :=
  Primrec₂ Nat.pair ∧ Primrec Nat.unpair ∧
  (∀ t, Primrec₂ (node t)) ∧
  ∀ m, Primrec (fun p : ℕ × ℕ × ℕ => run m p.1 p.2.1 p.2.2)

def treeAgreement_type : Prop :=
  Function.Injective code ∧
  (∀ m i j p, run m i j (code p) = result m i j p) ∧
  ∀ b n c, valid b n c ↔ ∃ p, code p = c ∧ fits b n p

def formulaAgreement_type : Prop :=
  (∀ {α : Type} (f : α → ℕ) {n} (p : L.BoundedFormula α n), fits false n (tree f p)) ∧
  (∀ k (p : TupleForm k), stat .width 0 (tree Fin.val p) ≤ k) ∧
  (∀ (p : Named) i j, tree id (p.subst (fun x => .var (if x = i then j else x))) =
    mapVars (rename false i j) (tree id p)) ∧
  (∀ (p : Named) i, tree id (JointFoundations.FND03.bindName i p) =
    mapVars (rename true i 0) (tree id p)) ∧
  ∀ n p, fits false n p → ∃ q : L.BoundedFormula ℕ n, tree id q = p

def internalCodes_type : Prop :=
  ∃ P : Instr → TupleForm 5, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets

def standardCodes_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ D : Machine E o, D.Laws →
    (∀ m i j c, D.compute m (D.ops.num i) (D.ops.num j) (D.ops.num c) =
      D.ops.num (run m i j c)) ∧
    (∀ b n c, D.accepts b (D.ops.num n) (D.ops.num c) ↔ valid b n c) ∧
    (∀ b c, D.sectionOK b (D.ops.num c) ↔
      valid b 0 c.unpair.2 ∧ run .width 0 0 c.unpair.2 ≤ c.unpair.1 + 1) ∧
    (WellFounded E → ∀ b n c, D.accepts b (D.ops.num n) c ↔
      ∃ p, D.ops.num (code p) = c ∧ fits b n p)

end Specs.JointFoundations.FND02
