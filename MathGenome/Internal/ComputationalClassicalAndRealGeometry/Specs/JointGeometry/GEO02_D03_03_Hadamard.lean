import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Specs.JointGeometry.GEO02_D03_03_Hadamard

/-- The determinant estimate used for each integral Cramer matrix in GEO02-D03-03. -/
def det_abs_le_hadamard_type : Prop :=
  ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (H : ℝ),
    0 < r → 1 ≤ H → (∀ i j, |(A i j : ℝ)| ≤ H) →
    |(A.det : ℝ)| ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r

end Specs.JointGeometry.GEO02_D03_03_Hadamard
