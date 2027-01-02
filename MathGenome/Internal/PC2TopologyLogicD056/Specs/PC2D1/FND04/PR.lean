import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PRScheme
import Mathlib.Computability.Primrec.List

namespace PC2D1.FND04.PRScheme

def Represents {n : ℕ} (f : (Fin n → ℕ) → ℕ) : Prop := ∃ s : PRScheme n, s.eval = f

def first {α : Type} (b : α → ℕ) (p : α → ℕ → Bool) (x : α) : ℕ :=
  (List.range (b x)).findIdx (p x)

/-- Arity, constructor tag, scalar payload and ordered children. -/
abbrev Node := ℕ × ℕ × ℕ × List ℕ

def pack (d : Node) := Encodable.encode d + 1
def unpack (k : ℕ) := (Encodable.decode (α := Node) (k - 1)).getD default
def arity (k : ℕ) := (unpack k).1
def tag (k : ℕ) := (unpack k).2.1

def code : {n : ℕ} → PRScheme n → ℕ
  | n, .zero => pack (n, 0, 0, [])
  | _, .succ => pack (1, 1, 0, [])
  | n, .proj i => pack (n, 2, i.val, [])
  | n, .comp f gs => pack (n, 3, code f, List.ofFn fun i => code (gs i))
  | n+1, .prec g h => pack (n+1, 4, code g, [code h])

def Valid (n k : ℕ) : Prop := ∃ s : PRScheme n, code s = k

/-- Total parser with zero as fallback. Only the syntax tree is recovered. -/
def parse : ℕ → (n : ℕ) → ℕ → PRScheme n
  | 0, _, _ => zero
  | t+1, n, k =>
    let d := unpack k
    let a := d.2.2.1
    let l := d.2.2.2
    if d.2.1 = 1 then
      if e : 1 = n then e ▸ succ else zero
    else if d.2.1 = 2 then
      if e : a < n then proj ⟨a,e⟩ else zero
    else if d.2.1 = 3 then
      comp (parse t (arity a) a) (fun i => parse t n (l.getD i.val 0))
    else if d.2.1 = 4 then
      match n with
      | 0 => zero
      | m+1 => prec (parse t m a) (parse t (m+2) (l.getD 0 0))
    else zero

def readCode (n k : ℕ) : PRScheme n := parse k n k

namespace Spec

def equivalence : Prop := ∀ {n : ℕ} (f : (Fin n → ℕ) → ℕ),
  Represents f ↔ Primrec (fun v : List.Vector ℕ n => f v.get)

def tuple_iff : Prop := ∀ {n : ℕ} (f : (Fin n → ℕ) → ℕ), Represents f ↔ Primrec f

def arithmetic : Prop :=
  Primrec Nat.pred ∧ Primrec₂ Nat.add ∧ Primrec₂ Nat.mul ∧ Primrec₂ Nat.sub ∧
  Primrec₂ Nat.div ∧ Primrec₂ Nat.mod ∧ PrimrecRel (@Eq ℕ) ∧
  PrimrecRel ((· ≤ ·) : ℕ → ℕ → Prop) ∧ PrimrecRel ((· < ·) : ℕ → ℕ → Prop)

def tests : Prop := ∀ {α : Type} [Primcodable α] {p q : α → Prop} [DecidablePred p]
  {f g : α → ℕ}, PrimrecPred p → PrimrecPred q → Primrec f → Primrec g →
  PrimrecPred (¬p ·) ∧ PrimrecPred (fun x => p x ∧ q x) ∧ PrimrecPred (fun x => p x ∨ q x) ∧
  Primrec (fun x => if p x then f x else g x) ∧ Primrec (fun x => if p x then 1 else (0 : ℕ))

def bounded : Prop := ∀ {α : Type} [Primcodable α] {b : α → ℕ} {p : α → ℕ → Prop},
  Primrec b → PrimrecRel p →
  PrimrecPred (fun x => ∀ i < b x, p x i) ∧ PrimrecPred (fun x => ∃ i < b x, p x i)

def search : Prop := ∀ {α : Type} [Primcodable α] {b : α → ℕ} {p : α → ℕ → Bool},
  Primrec b → Primrec₂ p → Primrec (first b p)

def least : Prop := ∀ {α : Type} (b : α → ℕ) (p : α → ℕ → Bool) (x : α),
  first b p x ≤ b x ∧ (first b p x < b x → p x (first b p x) = true) ∧
  (∀ i < first b p x, p x i = false) ∧
  (first b p x = b x ↔ ∀ i < b x, p x i = false)

def syntaxPR : Prop := Primrec pack ∧ Primrec unpack ∧ Primrec arity ∧ Primrec tag ∧
  PrimrecRel Valid ∧ PrimrecPred (fun k => Valid (arity k) k) ∧
  PrimrecRel (fun t k => Valid (arity k) k ∧ tag k = t)

def roundtrip : Prop := ∀ {n : ℕ} (s : PRScheme n), arity s.code = n ∧ readCode n s.code = s
def validity : Prop := ∀ n k, Valid n k ↔ (readCode n k).code = k

end Spec
end PC2D1.FND04.PRScheme
