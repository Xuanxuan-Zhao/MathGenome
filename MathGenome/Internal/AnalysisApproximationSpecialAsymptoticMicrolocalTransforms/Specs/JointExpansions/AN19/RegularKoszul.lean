import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Ideal.Span

noncomputable section
universe u
namespace JointExpansions.AN19.Koszul

/-- Degree zero is R. Index n in pos denotes degree n+1. -/
structure Data (R : Type u) [CommRing R] where
  pos : ℕ → Type u
  [group : ∀ n, AddCommGroup (pos n)]
  [modulePos : ∀ n, Module R (pos n)]
  first : pos 0 →ₗ[R] R
  higher : ∀ n, pos (n+1) →ₗ[R] pos n

attribute [instance] Data.group Data.modulePos

variable {R : Type u} [CommRing R]

def empty (R : Type u) [CommRing R] : Data R where
  pos _ := Fin 0 → R
  first := 0
  higher _ := 0

/-- Split subsets according to absence or presence of the last index.
Order each subset newest first, so deleting the newest index has sign +,
and every deletion after it has the opposite of its old sign. -/
def cone (C : Data R) (a : R) : Data R where
  pos
    | 0 => C.pos 0 × R
    | n+1 => C.pos (n+1) × C.pos n
  group
    | 0 => inferInstanceAs (AddCommGroup (C.pos 0 × R))
    | n+1 => inferInstanceAs (AddCommGroup (C.pos (n+1) × C.pos n))
  modulePos
    | 0 => inferInstanceAs (Module R (C.pos 0 × R))
    | n+1 => inferInstanceAs (Module R (C.pos (n+1) × C.pos n))
  first := C.first.coprod (a • LinearMap.id)
  higher
    | 0 => ((C.higher 0).coprod (a • LinearMap.id)).prod
        (LinearMap.coprod 0 (-C.first))
    | n+1 => ((C.higher (n+1)).coprod (a • LinearMap.id)).prod
        (LinearMap.coprod 0 (-C.higher n))

def complex (xs : List R) : Data R := xs.foldl cone (empty R)

def symbols (xs : List R) : Ideal R := Ideal.span {r | r ∈ xs}

/-- Non-zero-divisor condition modulo each preceding ideal.
No properness hypothesis is needed. -/
def regular (xs : List R) : Prop :=
  ∀ (l : List R) (a : R) (t : List R), xs = l ++ a :: t →
    ∀ b : R, a * b ∈ symbols l → b ∈ symbols l

def Data.SquareZero (C : Data R) : Prop :=
  (∀ x, C.first (C.higher 0 x) = 0) ∧
  ∀ n x, C.higher n (C.higher (n+1) x) = 0

def Data.ExactPositive (C : Data R) : Prop :=
  (∀ x, C.first x = 0 → ∃ y, C.higher 0 y = x) ∧
  ∀ n x, C.higher n x = 0 → ∃ y, C.higher (n+1) y = x

def squareZeroType : Prop := ∀ (R : Type u) [CommRing R] (xs : List R),
  (complex xs).SquareZero

/-- Since degree zero is R with outgoing map zero, H₀ is R modulo this range. -/
def rangeType : Prop := ∀ (R : Type u) [CommRing R] (xs : List R),
  LinearMap.range (complex xs).first = symbols xs

def exactType : Prop := ∀ (R : Type u) [CommRing R] (xs : List R),
  regular xs → (complex xs).ExactPositive

end JointExpansions.AN19.Koszul
