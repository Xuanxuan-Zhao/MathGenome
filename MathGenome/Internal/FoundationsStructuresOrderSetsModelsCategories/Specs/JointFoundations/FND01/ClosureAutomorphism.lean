import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open Polynomial

namespace Specs.JointFoundations.FND01

def irreducibleXSqSubTwo : Prop :=
  Irreducible (X ^ 2 - 2 : ℚ[X])

/-- The other extension of the identity on ℚ exchanges the square roots of two. -/
def closureAutomorphism : Prop :=
  ∃ (a : AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    a ^ 2 = 2 ∧ -a ≠ a ∧ σ a = -a ∧ σ ≠ 1

end Specs.JointFoundations.FND01
