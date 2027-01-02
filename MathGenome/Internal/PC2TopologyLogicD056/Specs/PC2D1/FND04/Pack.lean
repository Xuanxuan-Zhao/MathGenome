import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PR

namespace PC2D1.FND04.Pack

def pack (x y : ℕ) := (x + y)^2 + x + 1

/-- Search the row x of the bounded square, returning k on failure. -/
def row (k x : ℕ) :=
  PRScheme.first Prod.fst (fun p y => decide (pack p.2 y = p.1)) (k,x)

def column (k : ℕ) :=
  PRScheme.first id (fun t x => decide (row t x < t)) k

def left (k : ℕ) := if column k < k then column k else 0
def right (k : ℕ) := if column k < k then row k (column k) else 0

def payload (xs : List ℕ) := xs.foldr pack 0
def rest (k i : ℕ) := right^[i] k
def read (k i : ℕ) := left (rest k i)
def entries (k n : ℕ) := (List.range n).map (read k)
def HasLength (k n : ℕ) := payload (entries k n) = k

namespace Spec

def packPR : Prop := Primrec₂ pack
def injective : Prop := ∀ {x y a b}, pack x y = pack a b → x = a ∧ y = b
def bounds : Prop := ∀ x y, x < pack x y ∧ y < pack x y
def decodePR : Prop := Primrec left ∧ Primrec right
def decode : Prop := ∀ x y, left (pack x y) = x ∧ right (pack x y) = y
def fallback : Prop := ∀ k, (∀ x y, pack x y ≠ k) → left k = 0 ∧ right k = 0
def payloadPR : Prop := Primrec payload
def projectionsPR : Prop := Primrec₂ rest ∧ Primrec₂ read ∧ Primrec₂ entries
def lengthPR : Prop := PrimrecRel HasLength
def length_iff : Prop := ∀ k n, HasLength k n ↔ ∃ xs, payload xs = k ∧ xs.length = n
def project : Prop := ∀ xs i, rest (payload xs) i = payload (xs.drop i) ∧
  read (payload xs) i = xs.getD i 0
def recover : Prop := ∀ xs, entries (payload xs) xs.length = xs
def unique : Prop := Function.Injective payload
def smaller : Prop := ∀ xs x, x ∈ xs → x < payload xs

end Spec
end PC2D1.FND04.Pack
