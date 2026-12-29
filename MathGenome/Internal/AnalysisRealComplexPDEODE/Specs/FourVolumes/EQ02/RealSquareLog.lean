import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open scoped Matrix.Norms.Operator

namespace FourVolumes.EQ02

def RealSquareLog : Prop :=
  ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), IsUnit M →
    ∃ L : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp L = M ^ 2

end FourVolumes.EQ02
