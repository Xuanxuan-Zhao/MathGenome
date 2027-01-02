import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pack
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PC2D1.FND04.Records

def modulus (d i : ℕ) := 1 + (i+1)*d
def beta (b d i : ℕ) := b % modulus d i
def stride (L K : ℕ) := (K+1) * L.factorial
def bound (L d : ℕ) := ∏ i ∈ Finset.range L, modulus d i
def solve (L d : ℕ) (u : ℕ → ℕ) :=
  PRScheme.first (fun _ : Unit => bound L d)
    (fun _ b => decide (∀ i < L, beta b d i = u i)) ()

def mk (L b d : ℕ) := Pack.pack L (Pack.pack b d)
def length := Pack.left
def num (r : ℕ) := Pack.left (Pack.right r)
def step (r : ℕ) := Pack.right (Pack.right r)
def read (r i : ℕ) := if i < length r then beta (num r) (step r) i else 0
def restrict (r n : ℕ) := mk (min n (length r)) (num r) (step r)
def empty := mk 0 0 0
def desired (r x i : ℕ) := if i < length r then read r i else x
def extend (r x : ℕ) :=
  let L := length r + 1
  let d := stride L (num r + x)
  mk L (solve L d (desired r x)) d

namespace Spec

def arithmeticPR : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => beta p.1 p.2.1 p.2.2) ∧
  Primrec₂ stride ∧ Primrec₂ bound
def solvePR : Prop := ∀ {α : Type} [Primcodable α] {L d : α → ℕ} {u : α → ℕ → ℕ},
  Primrec L → Primrec d → Primrec₂ u → Primrec (fun a => solve (L a) (d a) (u a))
def coprime : Prop := ∀ L K i j : ℕ, i < L → j < L → i ≠ j →
  Nat.Coprime (modulus (stride L K) i) (modulus (stride L K) j)
def solution : Prop := ∀ L K (u : ℕ → ℕ), (∀ i < L, u i ≤ K) →
  let d := stride L K
  let b := solve L d u
  b < bound L d ∧ (∀ i < L, beta b d i = u i) ∧
    ∀ c, (∀ i < L, beta c d i = u i) → b ≤ c
def operationsPR : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => mk p.1 p.2.1 p.2.2) ∧
  Primrec length ∧ Primrec num ∧ Primrec step ∧ Primrec₂ read ∧
  Primrec₂ restrict ∧ Primrec₂ extend
def access : Prop := ∀ L b d, length (mk L b d) = L ∧ num (mk L b d) = b ∧
  step (mk L b d) = d ∧ ∀ i < L, read (mk L b d) i = beta b d i
def outside : Prop := ∀ r i, length r ≤ i → read r i = 0
def initial : Prop := length empty = 0
def restriction : Prop := ∀ r n, length (restrict r n) = min n (length r) ∧
  ∀ i < n, read (restrict r n) i = read r i
def extension : Prop := ∀ r x, length (extend r x) = length r + 1 ∧
  (∀ i < length r, read (extend r x) i = read r i) ∧ read (extend r x) (length r) = x
def represent : Prop := ∀ xs : List ℕ, ∃ r, length r = xs.length ∧
  ∀ i, read r i = xs.getD i 0

end Spec
end PC2D1.FND04.Records
