import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

namespace Specs.JointGeometry.GEO03_D01_04

/-- Lagrange's four-square theorem for positive integers. -/
def PositiveIntegerSumFourSquares : Prop :=
  ∀ q : ℤ, 0 < q → ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = q

/-- The standard form on four rational coordinates is isometric to its scaling
by any positive integer. -/
def RationalFourDimensionalScaling : Prop :=
  ∀ q : ℤ, 0 < q →
    QuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 4 => (1 : ℚ)))
      (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 4 => (q : ℚ)))

end Specs.JointGeometry.GEO03_D01_04
