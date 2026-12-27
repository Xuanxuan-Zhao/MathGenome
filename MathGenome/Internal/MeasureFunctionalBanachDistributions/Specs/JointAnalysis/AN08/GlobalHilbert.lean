import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace JointAnalysis.AN08

universe u

/-- The norm given by a new inner product is compared to the original norm. -/
def HilbertBounds {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : ℝ) (b : InnerProductSpace.Core ℝ X) : Prop :=
  ∀ x : X, ‖x‖ ≤ Real.sqrt (b.inner x x) ∧ Real.sqrt (b.inner x x) ≤ D * ‖x‖

def GlobalHilbertSpec : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : ℝ), 1 ≤ D →
    (∀ E : Submodule ℝ X, FiniteDimensional ℝ E →
      ∃ b : InnerProductSpace.Core ℝ E, HilbertBounds D b) →
    ∃ b : InnerProductSpace.Core ℝ X, HilbertBounds D b ∧
      @CompleteSpace X b.toNormedAddCommGroup.toMetricSpace.toUniformSpace

end JointAnalysis.AN08
