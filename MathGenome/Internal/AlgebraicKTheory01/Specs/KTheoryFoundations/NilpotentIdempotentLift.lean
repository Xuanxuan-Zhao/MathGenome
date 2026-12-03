import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs

namespace Specs.KTheoryFoundations

/-- Idempotents in finite matrix rings lift under entrywise reduction by a
nilpotent two-sided ideal of an associative unital ring. -/
def matrixIdempotentLift : Prop :=
  ∀ {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided], IsNilpotent I →
    ∀ (n : ℕ) (e : Matrix (Fin n) (Fin n) (R ⧸ I)), IsIdempotentElem e →
      ∃ E : Matrix (Fin n) (Fin n) R,
        IsIdempotentElem E ∧ (Ideal.Quotient.mk I).mapMatrix E = e

end Specs.KTheoryFoundations
