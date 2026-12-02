import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Signatures
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorIdentity

/-! Identities for idempotent operations in the CSP chapter. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe u

variable {A : Type u} {n : Nat}

/-- The Taylor condition for operations of arity at least two. -/
abbrev IsTaylor (f : (Fin n → A) → A) : Prop :=
  Tame.IsCSPTaylorOperation f

/-- The input with background value `x` and exceptional value `y` at slot `i`. -/
def oneException (i : Fin n) (x y : A) : Fin n → A :=
  fun j => if j = i then y else x

/-- Weak near-unanimity asks that the result be independent of the exceptional slot. -/
def IsWNU (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ Tame.IsIdempotentOperation f ∧
    ∀ (x y : A) (i j : Fin n), f (oneException i x y) = f (oneException j x y)

/-- A cyclic operation is unchanged when its input is rotated by one slot. -/
def IsCyclic (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ Tame.IsIdempotentOperation f ∧
    ∀ a : Fin n → A, f (a ∘ finRotate n) = f a

/-- The idempotent four-ary Siggers condition in CS05. -/
def IsSiggers (s : (Fin 4 → A) → A) : Prop :=
  Tame.IsIdempotentOperation s ∧ ∀ x y z : A, s ![y, x, y, z] = s ![x, y, z, x]

/-- Special WNU requires the map on the exceptional value to be idempotent. -/
def IsSpecialWNU (w : (Fin n → A) → A) : Prop :=
  IsWNU w ∧ ∀ (i : Fin n) (x y : A),
    w (oneException i x (w (oneException i x y))) = w (oneException i x y)

/-- In a WNU operation the special identity can be checked at any fixed slot,
in particular at the first slot as in CS16. -/
theorem isSpecialWNU_iff_at (w : (Fin n → A) → A) (i : Fin n) :
    IsSpecialWNU w ↔ IsWNU w ∧ ∀ x y : A,
      w (oneException i x (w (oneException i x y))) = w (oneException i x y) := by
  constructor
  · rintro ⟨hwnu, h⟩
    exact ⟨hwnu, h i⟩
  · rintro ⟨hwnu, h⟩
    refine ⟨hwnu, fun j x y => ?_⟩
    have sameSlot := hwnu.2.2
    calc
      w (oneException j x (w (oneException j x y))) =
          w (oneException i x (w (oneException j x y))) := sameSlot x _ j i
      _ = w (oneException i x (w (oneException i x y))) := by rw [sameSlot x y j i]
      _ = w (oneException i x y) := h x y
      _ = w (oneException j x y) := sameSlot x y i j

/-- The common signature for algebras with one designated operation of arity `n`. -/
def oneOperationSignature (n : Nat) : Signature.{0} :=
  Signature.ofArity Unit (fun _ => n)

/-- Interpret the unique operation symbol by the given table on `A`. -/
def oneOperationAlgebra (f : (Fin n → A) → A) : Algebra (oneOperationSignature n) A :=
  Algebra.ofOperations (oneOperationSignature n) A (fun _ => f)

@[simp] theorem oneOperationAlgebra_op (f : (Fin n → A) → A)
    (s : (oneOperationSignature n).Symbol) (a : Fin n → A) :
    (oneOperationAlgebra f).op s a = f a := rfl

end TopicsUA.CSP
