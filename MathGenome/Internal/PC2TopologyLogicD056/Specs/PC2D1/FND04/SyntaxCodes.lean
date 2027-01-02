import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pack

namespace PC2D1.FND04.SyntaxCodes
open Arithmetic Pack HilbertSyntax
variable {P : List ℕ}

def opTag : {n : ℕ} → Op n → ℕ
  | _, .zero => 1
  | _, .succ => 2
  | _, .add => 3
  | _, .mul => 4

def term : Tm P → ℕ
  | .var i => pack 0 i
  | .func f ts => pack (opTag f) (payload (List.ofFn fun j => term (ts j)))

def form : Fm P → ℕ
  | .equal s t => pack 5 (payload [term s, term t])
  | .neg a => pack 6 (payload [form a])
  | .imp a b => pack 7 (payload [form a, form b])
  | .all i a => pack 8 (payload [i, form a])
  | .atom r ts => pack (9 + r.val.val) (payload (List.ofFn fun j => term (ts j)))

def expanded (a : FOL.WithEq (lang P)) := form (Formula.expand a)

abbrev Trees (P : List ℕ) := Tm P × Fm P
def base (P : List ℕ) : Trees P := (zero, .equal zero zero)

def predTree (P : List ℕ) (j : ℕ) (ts : ℕ → Tm P) : Fm P :=
  if h : j < P.length then
    .atom (n := P.get ⟨j,h⟩) ⟨⟨j,h⟩,rfl⟩ (fun i => ts i.val)
  else (base P).2

def step (P : List ℕ) (k : ℕ) (l : List (Trees P)) : Trees P :=
  let t := left k
  let p := right k
  let child := fun i => l.getD (read p i) (base P)
  let s := fun i => (child i).1
  let a := fun i => (child i).2
  (if t = 0 then .var p else if t = 2 then succ (s 0) else
   if t = 3 then add (s 0) (s 1) else if t = 4 then mul (s 0) (s 1) else zero,
   if t = 5 then .equal (s 0) (s 1) else if t = 6 then .neg (a 0) else
   if t = 7 then .imp (a 0) (a 1) else if t = 8 then .all (read p 0) (a 1)
   else predTree P (t - 9) s)

def table (P : List ℕ) : ℕ → List (Trees P)
  | 0 => []
  | k+1 => table P k ++ [step P k (table P k)]

def parse (P : List ℕ) (k : ℕ) := step P k (table P k)
abbrev validT (P : List ℕ) (k : ℕ) := term (parse P k).1 = k
abbrev validF (P : List ℕ) (k : ℕ) := form (parse P k).2 = k

def indicesT : Tm P → List ℕ
  | .var x => [x]
  | .func _ ts => (List.ofFn fun j => indicesT (ts j)).flatten

def indicesF : Fm P → List ℕ
  | .atom _ ts => (List.ofFn fun j => indicesT (ts j)).flatten
  | .equal s t => indicesT s ++ indicesT t
  | .neg a => indicesF a
  | .imp a b => indicesF a ++ indicesF b
  | .all x a => x :: indicesF a

def indices (P : List ℕ) (k : ℕ) :=
  if validT P k then indicesT (parse P k).1 else
  if validF P k then indicesF (parse P k).2 else []
def occurs (P : List ℕ) (x k : ℕ) := x ∈ indices P k
def maximum (P : List ℕ) (k : ℕ) := (indices P k).foldr max 0
def free (P : List ℕ) (x k : ℕ) :=
  (validT P k ∧ x ∈ (parse P k).1.varFinset) ∨ (validF P k ∧ x ∈ (parse P k).2.fv)
abbrev closed (P : List ℕ) (k : ℕ) := validT P k ∧ (parse P k).1.varFinset = ∅

def replace (x : ℕ) (r : Tm P) : Fm P → Fm P
  | .atom p ts => .atom p fun i => (ts i).subst (FOL.single x r)
  | .equal s t => .equal (s.subst (FOL.single x r)) (t.subst (FOL.single x r))
  | .neg a => .neg (replace x r a)
  | .imp a b => .imp (replace x r a) (replace x r b)
  | .all y a => if y = x then .all y a else .all y (replace x r a)

def subst (P : List ℕ) (q : ℕ × ℕ) (k : ℕ) :=
  let r := (parse P q.2).1
  if closed P q.2 then
    if validT P k then term ((parse P k).1.subst (FOL.single q.1 r))
    else if validF P k then form (replace q.1 r (parse P k).2) else 0
  else 0

namespace Spec
def roundtrip : Prop := ∀ P, (∀ t : Tm P, (parse P (term t)).1 = t) ∧
  (∀ a : Fm P, (parse P (form a)).2 = a)
def recognition : Prop := ∀ P, PrimrecPred (validT P) ∧ PrimrecPred (validF P) ∧
  ∀ k, (validT P k ↔ ∃ t : Tm P, term t = k) ∧ (validF P k ↔ ∃ a : Fm P, form a = k) ∧
    ¬ (validT P k ∧ validF P k)
def operations : Prop := ∀ P, Primrec (fun n => term (numeral (P := P) n)) ∧
  Primrec (indices P) ∧ PrimrecRel (occurs P) ∧ Primrec (maximum P) ∧
  PrimrecRel (free P) ∧ PrimrecPred (closed P) ∧ Primrec₂ (subst P)
def agreement : Prop := ∀ P x (r : Tm P), r.varFinset = ∅ →
  (∀ t : Tm P, subst P (x, term r) (term t) = term (t.subst (FOL.single x r))) ∧
  (∀ a : Fm P, replace x r a = a.inst x r ∧ subst P (x, term r) (form a) = form (a.inst x r))
end Spec
end PC2D1.FND04.SyntaxCodes
