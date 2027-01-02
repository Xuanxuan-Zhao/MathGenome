import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pair
import Mathlib.Computability.Partrec

namespace PC2D1.FND05
open FND04 FND04.PairData

inductive PartialTree : ℕ → Type where
  | zero {n} : PartialTree n
  | succ : PartialTree 1
  | proj {n} (i : Fin n) : PartialTree n
  | comp {n m} (f : PartialTree m) (gs : Fin m → PartialTree n) : PartialTree n
  | prec {n} (g : PartialTree n) (h : PartialTree (n+2)) : PartialTree (n+1)
  | mu {n} (g : PartialTree (n+1)) : PartialTree n

namespace PartialTree

def liftPR : {n : ℕ} → PRScheme n → PartialTree n
  | _, .zero => zero
  | _, .succ => succ
  | _, .proj i => proj i
  | _, .comp f gs => comp (liftPR f) (fun i => liftPR (gs i))
  | _, .prec g h => prec (liftPR g) (liftPR h)

def gather {m : ℕ} (p : Fin m → Part ℕ) : Part (Fin m → ℕ) :=
  ⟨∀ i, (p i).Dom, fun h i => (p i).get (h i)⟩

def eval : {n : ℕ} → PartialTree n → (Fin n → ℕ) → Part ℕ
  | _, .zero, _ => Part.some 0
  | _, .succ, x => Part.some (x 0 + 1)
  | _, .proj i, x => Part.some (x i)
  | _, .comp f gs, x => (gather fun i => eval (gs i) x).bind (eval f)
  | n+1, .prec g h, x =>
    Nat.recAux (motive := fun _ => Part ℕ) (eval g (Fin.init x))
      (fun j r => r.bind fun v => eval h (Fin.snoc (Fin.snoc (Fin.init x) j) v))
      (x (Fin.last n))
  | _, .mu g, x =>
    Nat.rfind (fun j => Part.map (fun v => decide (v = 0)) (eval g (Fin.snoc x j)))

def unpackTuple : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | 1, u => fun _ => u
  | n+2, u => Fin.cons (fstT u) (unpackTuple (n+1) (sndT u))

/-- At arity zero all inputs are interpreted as the empty tuple. -/
def packedEval {n} (s : PartialTree n) (u : ℕ) := eval s (unpackTuple n u)

open PRScheme (pack unpack arity)

/-- Same tags as primitive syntax, with tag 5 for strict minimization. -/
def code : {n : ℕ} → PartialTree n → ℕ
  | n, .zero => pack (n, 0, 0, [])
  | _, .succ => pack (1, 1, 0, [])
  | n, .proj i => pack (n, 2, i.val, [])
  | n, .comp f gs => pack (n, 3, code f, List.ofFn fun i => code (gs i))
  | n+1, .prec g h => pack (n+1, 4, code g, [code h])
  | n, .mu g => pack (n, 5, code g, [])

/-- Fuel bounds depth. A malformed node may be replaced with zero.
Re-encoding the output decides whether the original code was valid. -/
def parse : ℕ → (n : ℕ) → ℕ → PartialTree n
  | 0, _, _ => zero
  | t+1, n, k =>
    let d := unpack k
    let a := d.2.2.1
    let l := d.2.2.2
    match d.2.1 with
    | 1 => if e : 1 = n then e ▸ succ else zero
    | 2 => if e : a < n then proj ⟨a,e⟩ else zero
    | 3 => comp (parse t l.length a) (fun i => parse t n (l.getD i.val 0))
    | 4 => match n with
      | 0 => zero
      | m+1 => prec (parse t m a) (parse t (m+2) (l.getD 0 0))
    | 5 => mu (parse t (n+1) a)
    | _ => zero

def readCode (n k : ℕ) := parse k n k

namespace Spec
def EvalType := ∀ {n : ℕ}, PartialTree n → (Fin n → ℕ) → Part ℕ
def strict : Prop := ∀ {n m} (f : PartialTree m) (gs : Fin m → PartialTree n)
    (x : Fin n → ℕ) (v : ℕ), v ∈ eval (comp f gs) x ↔
    ∃ y : Fin m → ℕ, (∀ i, y i ∈ eval (gs i) x) ∧ v ∈ eval f y
def base : Prop := ∀ {n} (g : PartialTree n) (h : PartialTree (n+2)) (x : Fin n → ℕ),
    eval (prec g h) (Fin.snoc x 0) = eval g x
def step : Prop := ∀ {n} (g : PartialTree n) (h : PartialTree (n+2)) (x : Fin n → ℕ) (j : ℕ),
    eval (prec g h) (Fin.snoc x (j+1)) =
    (eval (prec g h) (Fin.snoc x j)).bind fun v => eval h (Fin.snoc (Fin.snoc x j) v)
def search : Prop := ∀ {n} (g : PartialTree (n+1)) (x : Fin n → ℕ) (j : ℕ),
    j ∈ eval (mu g) x ↔ 0 ∈ eval g (Fin.snoc x j) ∧
      ∀ i < j, ∃ v ∈ eval g (Fin.snoc x i), v ≠ 0
def extension : Prop := ∀ {n} (g : PRScheme n) (x : Fin n → ℕ),
    eval (liftPR g) x = Part.some (g.eval x)
def packing : Prop := ∀ {n} (g : PartialTree n) (x : Fin n → ℕ),
    packedEval g (tupleT (List.ofFn x)) = eval g x
def decoding : Prop := ∀ {n} (g : PartialTree n), arity g.code = n ∧ readCode n g.code = g
end Spec
end PartialTree
end PC2D1.FND05
