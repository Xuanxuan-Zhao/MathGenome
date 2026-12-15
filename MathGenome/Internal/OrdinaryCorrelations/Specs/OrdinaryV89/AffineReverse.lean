import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OrdinaryV89.AffineReverseSpec

open AffineConvolutionsSpec (convolution oddPart reverseCoefficient unitPhase)

def reverseLocalBoundStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      Summable (fun j : ℕ ↦ ‖reverseCoefficient b (p ^ (j + 1))‖ / (p : ℝ) ^ (j + 1)) ∧
      (∑' j : ℕ, ‖reverseCoefficient b (p ^ (j + 1))‖ / (p : ℝ) ^ (j + 1)) ≤
        2 * ((1 - ‖b p‖) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))

def reverseConvolutionStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    Summable (fun p : Nat.Primes ↦ (1 - ‖b p.val‖) / (p.val : ℝ)) →
    Multiplicative (reverseCoefficient b) ∧
      (∀ n : ℕ, 0 < n → unitPhase b n = convolution (reverseCoefficient b) (oddPart b) n) ∧
      Summable (fun d : ℕ ↦ ‖reverseCoefficient b (d + 1)‖ / (d + 1 : ℝ))

end OrdinaryV89.AffineReverseSpec
