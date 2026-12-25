import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

namespace JointGeometry.Specs

open Polynomial Polynomial.Chebyshev

/-- The Chebyshev factor on the hyperbolic parametrization. -/
def chebyshevCoshSpec : Prop :=
  ∀ (r : ℕ) (u : ℝ), (T ℝ (r : ℤ)).eval (Real.cosh u) = Real.cosh ((r : ℝ) * u)

/-- Extrapolation from the maximum absolute value on the smaller interval. -/
def polynomialExtrapolationSpec : Prop :=
  ∀ (p : Polynomial ℝ) (r : ℕ), 1 ≤ r → p.natDegree ≤ r →
    ∀ (a b t : ℝ), 0 < a → a ≤ b → |t| ≤ b →
      |p.eval t| ≤ (T ℝ (r : ℤ)).eval (b / a) *
        sSup ((fun x : ℝ => |p.eval x|) '' Set.Icc (-a) a)

end JointGeometry.Specs
