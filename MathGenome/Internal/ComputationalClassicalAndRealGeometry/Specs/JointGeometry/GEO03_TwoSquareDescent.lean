import Mathlib.Algebra.Field.Rat

namespace Specs.JointGeometry.GEO03

/-- A positive integer represented by two rational squares is represented by two integer squares. -/
def twoIntegerSquaresOfRationalSquares : Prop :=
  ∀ q : ℤ, 0 < q →
    (∃ r s : ℚ, (q : ℚ) = r ^ 2 + s ^ 2) →
    ∃ a b : ℤ, q = a ^ 2 + b ^ 2

/-- Six has no representation as a sum of two integer squares. -/
def sixNotSumTwoIntegerSquares : Prop :=
  ¬ ∃ a b : ℤ, (6 : ℤ) = a ^ 2 + b ^ 2

end Specs.JointGeometry.GEO03
