import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

namespace Specs.JointGeometry.GEO03_BinaryReduction

local notation "D" n "," a => QuadraticMap.weightedSumSquares ℚ (fun _ : Fin n => (a : ℚ))

/-- Reduction of the rational scaling isometry in the Bruck–Ryser argument
to dimension two, together with the resulting rational sum of two squares. -/
def BinaryReduction : Prop :=
  ∀ q : ℕ, 0 < q → (q * (q + 1)) % 4 = 2 →
    (D (q * (q + 1)), 1).Equivalent (D (q * (q + 1)), (q : ℚ)) →
    (D 2, 1).Equivalent (D 2, (q : ℚ)) ∧
      ∃ r s : ℚ, (q : ℚ) = r ^ 2 + s ^ 2

end Specs.JointGeometry.GEO03_BinaryReduction
