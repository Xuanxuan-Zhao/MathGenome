import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

namespace FourVolumes.EQ01

/-- Generator in the state coordinates (displacement, velocity). -/
def dampedGenerator (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -z, -1]

/-- Displacement from unit initial displacement and zero velocity. -/
def dampedF₀ (z r : ℝ) : ℝ :=
  (NormedSpace.exp (r • dampedGenerator z)).mulVec ![1, 0] 0

/-- Displacement from zero initial displacement and unit velocity. -/
def dampedF₁ (z r : ℝ) : ℝ :=
  (NormedSpace.exp (r • dampedGenerator z)).mulVec ![0, 1] 0

def DampedModeType : Type := ℝ → ℝ → ℝ

end FourVolumes.EQ01
