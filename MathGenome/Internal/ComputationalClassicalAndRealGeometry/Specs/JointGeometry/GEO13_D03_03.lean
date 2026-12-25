import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_03_Extrapolate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_03_Markov

namespace JointGeometry.Specs

open Polynomial.Chebyshev MarkovBox

/-- Extrapolation in the uniform norm on a square. -/
def squareExtrapolationSpec : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℝ) (r : ℕ), 1 ≤ r → P.totalDegree ≤ r →
    ∀ (a b : ℝ), 0 < a → a ≤ b →
      squareSupNorm b P ≤ ((T ℝ (r : ℤ)).eval (b / a)) ^ 2 * squareSupNorm a P

/-- A single absolute constant works for both pure and mixed second partials. -/
def squareSecondPartialBoundSpec : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (b : ℝ), 0 < b → ∀ (r : ℕ), 1 ≤ r →
      ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ r →
        ∀ i j : Fin 2, squareSupNorm b (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) ≤
          C * ((r : ℝ) ^ 4 / b ^ 2) * squareSupNorm b P

/-- GEO13-D03-03, covering the hyperbolic identity, interval and square
extrapolation, and all second partials on the square. -/
def polynomialBoxEstimatesSpec : Prop :=
  chebyshevCoshSpec ∧ polynomialExtrapolationSpec ∧
  squareExtrapolationSpec ∧ squareSecondPartialBoundSpec

end JointGeometry.Specs
