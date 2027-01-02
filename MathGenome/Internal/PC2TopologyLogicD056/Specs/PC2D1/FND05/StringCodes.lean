import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PairData

/-! Variable-length numerical strings, including instruction and register tables. -/
namespace PC2D1.FND05.StringCodes
open PC2D1.FND04.PairData

/-- Prepend an entry to an already encoded string. -/
def cons (a v : Nat) : Nat := 1 + pairT a v

def code : List Nat → Nat
  | [] => 0
  | a :: v => cons a (code v)

def head : Nat → Nat
  | 0 => 0
  | u + 1 => fstT u

def tail : Nat → Nat
  | 0 => 0
  | u + 1 => sndT u

def tails (u : Nat) : Nat → Nat
  | 0 => u
  | i + 1 => tail (tails u i)

/-- Read a zero-based position, returning zero past the end. -/
def read (u i : Nat) : Nat := head (tails u i)

/-- Search through step u inclusive for the first empty suffix. -/
def length (u : Nat) : Nat :=
  ((List.range (u + 1)).find? (fun i => tails u i == 0)).getD (u + 1)

def decode (u : Nat) : List Nat := (List.range (length u)).map (read u)

def replace (u i a : Nat) : Nat :=
  if i < length u then code ((decode u).set i a) else u

def concat (u v : Nat) : Nat := code (decode u ++ decode v)

namespace Types

def encoder : Type := List Nat → Nat
def decoder : Type := Nat → List Nat
def ternary : Type := Nat → Nat → Nat → Nat

end Types
end PC2D1.FND05.StringCodes
