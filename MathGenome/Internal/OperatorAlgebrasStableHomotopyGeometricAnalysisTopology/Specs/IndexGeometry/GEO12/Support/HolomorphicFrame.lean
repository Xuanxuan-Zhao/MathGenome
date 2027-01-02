import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

open scoped ContDiff Matrix.Norms.Operator
open Metric Complex

namespace Specs.IndexGeometry.GEO12.HolomorphicFrame

/-- Local frame in a conformal coordinate, with ∂̄ = (∂x + i ∂y)/2. -/
def localFrameType : Prop :=
  ∀ (n : ℕ) (a : ℂ) (R : ℝ), 0 < R →
    ∀ A : ℂ → Matrix (Fin n) (Fin n) ℂ, ContDiffOn ℝ ∞ A (ball a R) →
    ∃ (r : ℝ) (G : ℂ → Matrix (Fin n) (Fin n) ℂ), 0 < r ∧ r < R ∧
      ContDiffOn ℝ ∞ G (ball a r) ∧ ∀ z ∈ ball a r, IsUnit (G z) ∧
        (2 : ℂ)⁻¹ • (fderiv ℝ G z 1 + I • fderiv ℝ G z I) = -(A z * G z)

end Specs.IndexGeometry.GEO12.HolomorphicFrame
