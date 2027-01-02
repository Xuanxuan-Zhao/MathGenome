import Init

/-! External numerical coding in FND04-D01 and FND05-C01. -/
namespace PC2D1.FND04.PairData

/-- Start of diagonal j in the enumeration by coordinate sum. -/
def T : Nat → Nat
  | 0 => 0
  | j + 1 => T j + j + 1

def pairT (x y : Nat) : Nat := T (x + y) + y

/-- Search in increasing order from 0 through u, with fallback 0. -/
def diagonalT (u : Nat) : Nat :=
  ((List.range (u + 1)).find? (fun j => decide (u < T (j + 1)))).getD 0

def sndT (u : Nat) : Nat := u - T (diagonalT u)

def fstT (u : Nat) : Nat := diagonalT u - sndT u

/-- Entries of a tuple whose arity is known separately. -/
def tupleT : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: xs => pairT x (tupleT (y :: xs))

namespace Types

def unary : Type := Nat → Nat
def binary : Type := Nat → Nat → Nat
def tuple : Type := List Nat → Nat

end Types
end PC2D1.FND04.PairData
