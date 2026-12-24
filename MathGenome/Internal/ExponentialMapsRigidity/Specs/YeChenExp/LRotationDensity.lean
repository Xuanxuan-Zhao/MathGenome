import Mathlib.Analysis.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational

namespace YeChenExp.Specs

/-- Every positive orbit of an irrational rotation is dense on the circle
through its starting point. -/
def irrationalRotationOrbitDense : Prop :=
  ∀ (θ : ℝ) (z : ℂ), Irrational (θ / (2 * Real.pi)) →
    closure {w : ℂ | ∃ n : ℕ, 0 < n ∧ w = (Circle.exp θ : ℂ) ^ n * z} =
      Metric.sphere (0 : ℂ) ‖z‖

/-- Positive multiples of two opposite displacements with irrational ratio
give a dense set of real displacements. -/
def positiveDifferencesDense : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → Irrational (a / b) →
    Dense {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = (m : ℝ) * a - (n : ℝ) * b}

end YeChenExp.Specs
