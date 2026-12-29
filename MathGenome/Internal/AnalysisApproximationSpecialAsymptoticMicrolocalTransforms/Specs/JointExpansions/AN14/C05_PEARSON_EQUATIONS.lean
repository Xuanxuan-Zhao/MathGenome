import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiPearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerrePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermitePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_CLASSICAL_INTERVAL

open Polynomial Polynomial.Chebyshev Specs.JointExpansions.AN13 JointExpansions.AN14
namespace Specs.JointExpansions.AN14

/-- Exact degree supplies a nonzero generator even for the constant mode. -/
def pearsonRow (n : ℕ) (P : ℝ[X]) (L : ℝ[X] → ℝ[X]) (μ : ℝ) : Prop :=
  P.degree = n ∧ L P + C μ * P = 0 ∧
    ∀ p : ℝ[X], L p + C μ * p = 0 ↔ ∃ c : ℝ, p = c • P

def pearsonEquations : Prop :=
  (∀ (a b : ℝ), -1 < a → -1 < b → ∀ n : ℕ,
    pearsonRow n (jacobi a b n) (jacobiOp a b) (jacobiEigenvalue a b n)) ∧
  (∀ a : ℝ, -1 < a → ∀ n : ℕ,
    pearsonRow n (laguerre a n) (laguerreOp a) n) ∧
  (∀ n : ℕ, pearsonRow n (hermitePhys n)
    (fun p => derivative (derivative p) - C 2 * X * derivative p) (2 * n)) ∧
  (∀ n : ℕ, legendre n = jacobi 0 0 n ∧ pearsonRow n (legendre n)
    (fun p => (1 - X^2) * derivative (derivative p) - C 2 * X * derivative p)
    (n * ((n : ℝ) + 1))) ∧
  (∀ n : ℕ, pearsonRow n (T ℝ n)
    (fun p => (1 - X^2) * derivative (derivative p) - X * derivative p)
    ((n : ℝ)^2)) ∧
  (∀ n : ℕ, pearsonRow n (U ℝ n)
    (fun p => (1 - X^2) * derivative (derivative p) - C 3 * X * derivative p)
    (n * ((n : ℝ) + 2)))

end Specs.JointExpansions.AN14
