import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes

namespace PC2D1.FND05.FullSecondOrder
open PC2D1.FND04 Arithmetic SyntaxCodes Pack
universe u
abbrev Key := ℕ × ℕ
abbrev Rel (D : Type u) (r : Key) := (Fin r.1 → D) → Prop
abbrev Env (D : Type u) := (r : Key) → Rel D r

/-- First-order blocks use the original arithmetic syntax. Relation names
are pairs of arity and index, in a separate variable sort. -/
inductive SO where
  | fo (a : Fm [])
  | app (r : Key) (ts : Fin r.1 → Tm [])
  | neg (a : SO)
  | imp (a b : SO)
  | conj (a b : SO)
  | all (x : ℕ) (a : SO)
  | bind (r : Key) (a : SO)

def fv : SO → Finset ℕ
  | .fo a => a.fv
  | .app _ ts => Finset.univ.biUnion fun i => (ts i).varFinset
  | .neg a | .bind _ a => fv a
  | .imp a b | .conj a b => fv a ∪ fv b
  | .all x a => (fv a).erase x

def rv : SO → Finset Key
  | .fo _ => ∅
  | .app r _ => {r}
  | .neg a | .all _ a => rv a
  | .imp a b | .conj a b => rv a ∪ rv b
  | .bind r a => (rv a).erase r

def Closed (a : SO) := fv a = ∅ ∧ rv a = ∅

def Sat {D : Type u} [Nonempty D] [(lang []).Structure D] :
    SO → (ℕ → D) → Env D → Prop
  | .fo a, v, _ => a.toFOL.Realize v
  | .app r ts, v, e => e r (fun i => (ts i).realize v)
  | .neg a, v, e => ¬Sat a v e
  | .imp a b, v, e => Sat a v e → Sat b v e
  | .conj a b, v, e => Sat a v e ∧ Sat b v e
  | .all x a, v, e => ∀ d : D, Sat a (Function.update v x d) e
  | .bind r a, v, e => ∀ R : Rel D r, Sat a v (Function.update e r R)

def relCode (r : Key) := pack 9 (payload [r.1,r.2])
def code : SO → ℕ
  | .fo a => pack 10 (payload [form a])
  | .app r ts => pack 11 (payload [relCode r, payload (List.ofFn fun i => term (ts i))])
  | .neg a => pack 12 (payload [code a])
  | .imp a b => pack 13 (payload [code a,code b])
  | .conj a b => pack 14 (payload [code a,code b])
  | .all x a => pack 15 (payload [x,code a])
  | .bind r a => pack 16 (payload [relCode r,code a])

def readRel (k : ℕ) : Key := (read (right k) 0, read (right k) 1)
def bad : SO := .neg (.fo (.equal zero zero))
def decode : ℕ → ℕ → SO
  | 0, _ => bad
  | n+1, k =>
    let x := read (right k) 0
    let y := read (right k) 1
    match left k with
    | 10 => .fo (parse [] x).2
    | 11 => .app (readRel x) fun i => (parse [] (read y i.val)).1
    | 12 => .neg (decode n x)
    | 13 => .imp (decode n x) (decode n y)
    | 14 => .conj (decode n x) (decode n y)
    | 15 => .all x (decode n y)
    | 16 => .bind (readRel x) (decode n y)
    | _ => bad

def sentence (k : ℕ) := code (decode k k) = k ∧ Closed (decode k k)
instance (k : ℕ) : Decidable (sentence k) := by unfold sentence Closed; infer_instance

def Valid (k : ℕ) : Prop := ∃ a, code a = k ∧ Closed a ∧
  ∀ (D : Type u) [Nonempty D] [(lang []).Structure D] (v : ℕ → D) (e : Env D), Sat a v e

def inductionSO : SO :=
  let X := fun t => SO.app (1,0) (fun _ => t)
  let x : Tm [] := .var 0
  .bind (1,0) (.imp (.conj (X zero) (.all 0 (.imp (X x) (X (succ x))))) (.all 0 (X x)))

def B : SO :=
  let x : Tm [] := .var 0
  let y : Tm [] := .var 1
  let both := fun a => SO.fo (.all 0 (.all 1 a))
  .conj (both (.imp (.equal (succ x) (succ y)) (.equal x y)))
  (.conj (.fo (.all 0 (.neg (.equal (succ x) zero))))
  (.conj (.fo (.all 0 (.equal (add x zero) x)))
  (.conj (both (.equal (add x (succ y)) (succ (add x y))))
  (.conj (.fo (.all 0 (.equal (mul x zero) zero)))
  (.conj (both (.equal (mul x (succ y)) (add (mul x y) x))) inductionSO)))))

def input (k : ℕ) := validF [] k ∧ (parse [] k).2.fv = ∅
instance (k : ℕ) : Decidable (input k) := by unfold input; infer_instance
def reduceCode (k : ℕ) :=
  if input k then code (.imp B (.fo (parse [] k).2)) else code bad

def Truth (k : ℕ) := ∃ a : Fm [], form a = k ∧ a.fv = ∅ ∧ ∀ v, TrueInNat a v

variable {D : Type u} [(lang []).Structure D]
open FirstOrder.Language.Structure
def Z : D := funMap (L := lang []) Op.zero Fin.elim0
def S (x : D) : D := funMap (L := lang []) Op.succ (fun _ => x)
def A (x y : D) : D := funMap (L := lang []) Op.add (fun i => if i.val = 0 then x else y)
def M (x y : D) : D := funMap (L := lang []) Op.mul (fun i => if i.val = 0 then x else y)
def iter (n : ℕ) : D := S^[n] Z

namespace Spec
def roundtrip : Prop := ∀ a, decode (code a) (code a) = a
def recognition : Prop := ∀ k, sentence k ↔ ∃ a, code a = k ∧ Closed a
def closedB : Prop := Closed B
def standardB : Prop := letI := standard
                        ∀ (v : ℕ → ℕ) (e : Env ℕ), Sat B v e
def categorical : Prop := ∀ (D : Type u) [Nonempty D] [(lang []).Structure D]
    (v : ℕ → D) (e : Env D), Sat B v e →
    Function.Bijective (iter (D := D)) ∧ (iter 0 : D) = Z ∧
    (∀ n, (iter (n+1) : D) = S (iter n)) ∧
    (∀ m n, (iter (m+n) : D) = A (iter m) (iter n)) ∧
    (∀ m n, (iter (m*n) : D) = M (iter m) (iter n))
def primitive : Prop := Primrec reduceCode
def transform : Prop := (∀ a : Fm [], a.fv = ∅ → reduceCode (form a) = code (.imp B (.fo a))) ∧
  (∀ k, ¬input k → reduceCode k = code bad) ∧ ∀ k, sentence (reduceCode k)
def reduction : Prop := ∀ k, Valid.{u} (reduceCode k) ↔ Truth k
def SOType := Type
def SOValue := SO
def codeType := SO → ℕ
def SatType := {D : Type u} → [Nonempty D] → [(lang []).Structure D] → SO → (ℕ → D) → Env D → Prop
def BType := SO
def ValidType := ℕ → Prop
def reduceCodeType := ℕ → ℕ
def TruthType := ℕ → Prop
def sentenceType := ℕ → Prop
end Spec
end PC2D1.FND05.FullSecondOrder
