import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OrdinaryV89.AffineForwardSpec

open AffineConvolutionsSpec (convolution forwardCoefficient unitPhase)

/-- The forward identity in the affine reduction, including the coefficient
bounds and absolute convergence on the positive integers. -/
def forwardConvolutionStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    Summable (fun p : Nat.Primes ↦ (1 - ‖b (p : ℕ)‖) / ((p : ℕ) : ℝ)) →
    Multiplicative (forwardCoefficient b) ∧
    (∀ n : ℕ, 0 < n → b n = convolution (forwardCoefficient b) (unitPhase b) n) ∧
    (∀ p : ℕ, p.Prime → ‖forwardCoefficient b p‖ = 1 - ‖b p‖) ∧
    (∀ p j : ℕ, p.Prime → 2 ≤ j → ‖forwardCoefficient b (p ^ j)‖ ≤ 2) ∧
    Summable (fun d : ℕ ↦ ‖forwardCoefficient b (d + 1)‖ / (d + 1 : ℝ))

end OrdinaryV89.AffineForwardSpec
