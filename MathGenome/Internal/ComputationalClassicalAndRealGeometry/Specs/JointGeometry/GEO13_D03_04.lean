import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04_Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.JointGeometry.GEO13

open MvPolynomial

/-- Every strictly positive perturbation belongs to the cube's quadratic module.
The ambient dimension is `2 + n`. -/
def cubePolynomial_mem_quadraticModule : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    cubePolynomial n ε ∈ generatedQuadraticModule cubeGenerator

/-- One positive constant works for every dimension and every displayed
quadratic-module representation with terms of total degree at most `r`. -/
def cubeDegreeLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (ε : ℝ) (r : ℕ)
      (σ₀ : CubePolynomial (2 + n)) (σ : Fin (2 + n) → CubePolynomial (2 + n)),
      0 < ε → ε ≤ 1 / 4 →
      σ₀ ∈ sumOfSquares _ →
      (∀ i, σ i ∈ sumOfSquares _) →
      cubePolynomial n ε = σ₀ + ∑ i, σ i * cubeGenerator i →
      σ₀.totalDegree ≤ r →
      (∀ i, (σ i * cubeGenerator i).totalDegree ≤ r) →
      c * ε ^ (-(1 / 8 : ℝ)) ≤ (r : ℝ)

/-- At zero perturbation the polynomial is nonnegative on the cube and
belongs to the preordering, but cannot be represented in the quadratic module. -/
def cubePolynomial_zero : Prop :=
  ∀ n : ℕ,
    (∀ x ∈ basicClosedSet (cubeGenerator (n := 2 + n)),
      0 ≤ eval x (cubePolynomial n 0)) ∧
    cubePolynomial n 0 ∈ generatedPreordering cubeGenerator ∧
    cubePolynomial n 0 ∉ generatedQuadraticModule cubeGenerator

end Specs.JointGeometry.GEO13
