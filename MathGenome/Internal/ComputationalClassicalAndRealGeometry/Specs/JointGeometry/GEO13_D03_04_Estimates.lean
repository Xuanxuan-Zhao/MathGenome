import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt

namespace JointGeometry.CubeDegree

/-- The two coordinate generators of the quadratic module on the square. -/
noncomputable def squareGenerator (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  1 - MvPolynomial.X i ^ 2

/-- Polynomial restriction to the line `t ↦ (1+t, 1-t)`. -/
noncomputable def diagonalRestriction (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  p.eval₂ Polynomial.C
    (fun i => if i = 0 then 1 + Polynomial.X else 1 - Polynomial.X)

/-- The bivariate sums-of-squares representation with its term degree bounds. -/
def BoundedSquareRepresentation (ε : ℝ) (r : ℕ)
    (s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ) : Prop :=
  s₀ ∈ Specs.JointGeometry.GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ) ∧
  s₁ ∈ Specs.JointGeometry.GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ) ∧
  s₂ ∈ Specs.JointGeometry.GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ) ∧
  squareGenerator 0 * squareGenerator 1 + MvPolynomial.C ε =
    s₀ + squareGenerator 0 * s₁ + squareGenerator 1 * s₂ ∧
  s₀.totalDegree ≤ r ∧ (squareGenerator 0 * s₁).totalDegree ≤ r ∧
  (squareGenerator 1 * s₂).totalDegree ≤ r

namespace Expected

/-- Estimates used in the small-degree case of GEO13-D03-04. -/
def diagonalEstimates : Prop :=
  ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (ε : ℝ) (r : ℕ) (s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ),
      0 < ε → ε ≤ 1 / 4 → 1 ≤ r →
      BoundedSquareRepresentation ε r s₀ s₁ s₂ →
      let δ := Real.sqrt ε
      (r : ℝ) * Real.sqrt δ ≤ 1 →
      let q := diagonalRestriction s₁
      (∀ t : ℝ, |t| ≤ δ → |q.derivative.derivative.eval t| ≤ C₂ * (r : ℝ) ^ 4) ∧
      0 ≤ q.eval 0 ∧ q.eval 0 ≤ C₃ * ε * (r : ℝ) ^ 2

end Expected
end JointGeometry.CubeDegree
