import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04_Estimates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace JointGeometry.CubeDegree.Expected

/-- A universal degree lower bound for bounded sums-of-squares representations
on the square, as in GEO13-D03-04. -/
def squareDegreeLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (ε : ℝ) (r : ℕ) (s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ),
      0 < ε → ε ≤ 1 / 4 →
      BoundedSquareRepresentation ε r s₀ s₁ s₂ →
      c * ε ^ (-(1 / 8 : ℝ)) ≤ (r : ℝ)

end JointGeometry.CubeDegree.Expected
