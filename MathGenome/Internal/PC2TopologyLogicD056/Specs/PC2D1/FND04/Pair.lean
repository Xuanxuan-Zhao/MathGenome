import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PairData
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PR
import Mathlib.Data.Part

namespace PC2D1.FND04.Pair
open PairData

def tupleN : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: xs => Nat.pair x (tupleN (y :: xs))

def convert (l r : ℕ → ℕ) (p : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, u => u
  | n+2, u => p (l u) (convert l r p (n+1) (r u))

def toNat := convert fstT sndT Nat.pair
def toTri := convert (fun u => u.unpair.1) (fun u => u.unpair.2) pairT

namespace Spec

def diagonal : Prop := ∀ u, diagonalT u ≤ u ∧ T (diagonalT u) ≤ u ∧
  u < T (diagonalT u + 1) ∧ ∀ j, T j ≤ u → u < T (j+1) → j = diagonalT u

def projections : Prop := ∀ x y, fstT (pairT x y) = x ∧ sndT (pairT x y) = y

def reconstruction : Prop := ∀ u, pairT (fstT u) (sndT u) = u ∧ fstT u ≤ u ∧ sndT u ≤ u

def primitive : Prop := Primrec T ∧ Primrec₂ pairT ∧ Primrec diagonalT ∧
  Primrec fstT ∧ Primrec sndT ∧ Primrec tupleT ∧ Primrec tupleN ∧
  ∀ n, Primrec (toNat n) ∧ Primrec (toTri n)

def recoding : Prop := ∀ xs : List ℕ, toNat xs.length (tupleT xs) = tupleN xs ∧
  toTri xs.length (tupleN xs) = tupleT xs

def evaluation : Prop := ∀ (f : ℕ → Part ℕ) (xs : List ℕ),
  (f ∘ toNat xs.length) (tupleT xs) = f (tupleN xs) ∧
  (f ∘ toTri xs.length) (tupleN xs) = f (tupleT xs)

end Spec
end PC2D1.FND04.Pair
