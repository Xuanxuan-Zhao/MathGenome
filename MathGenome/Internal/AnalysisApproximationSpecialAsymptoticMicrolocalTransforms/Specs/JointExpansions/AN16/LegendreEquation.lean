import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Jacobi
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN16

def legendreRodriguesType : Prop :=
  ∀ l : ℕ, legendre l = C ((2 ^ l * (l.factorial : ℝ))⁻¹) *
    (derivative^[l]) ((X ^ 2 - 1) ^ l)

def legendreNormalizedType : Prop :=
  ∀ l : ℕ, (legendre l).eval 1 = 1

def legendreEquationType : Prop :=
  ∀ l : ℕ, (1 - X ^ 2) * derivative (derivative (legendre l)) -
    2 * X * derivative (legendre l) + C ((l : ℝ) * (l + 1)) * legendre l = 0

def legendreOddZeroType : Prop :=
  ∀ j : ℕ, (legendre (2*j+1)).eval 0 = 0

def legendreEvenZeroType : Prop :=
  ∀ j : ℕ, (legendre (2*j)).eval 0 = (-1 : ℝ)^j * (4^j)⁻¹ * ((2*j).choose j : ℝ)

/-- Covers both real polynomials and the complex latitude averages of AN16. -/
def legendreUniqueType : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra ℝ K] (l : ℕ) (u : K[X]),
    (1 - X ^ 2) * derivative (derivative u) - 2 * X * derivative u +
      C ((l : K) * (l + 1)) * u = 0 →
    u = C (u.eval 1) * (legendre l).map (algebraMap ℝ K)

end Specs.JointExpansions.AN16
