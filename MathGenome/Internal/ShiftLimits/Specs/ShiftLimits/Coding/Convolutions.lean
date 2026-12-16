import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

namespace ShiftLimits.Coding.ConvolutionsSpec

open OrdinaryV89
open OrdinaryV89.AffineConvolutionsSpec (unitPhase oddPart forwardCoefficient reverseCoefficient)

/-- The two absolutely convergent divisor expansions in Section 29, with their
prime-power coefficients and the quantitative bound at odd primes. -/
def absolutelyConvergentConvolutionsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    Summable (fun p : Nat.Primes ↦ (1 - ‖b p.val‖) / (p.val : ℝ)) →
    let v := unitPhase b
    let bOdd := oddPart b
    let h := forwardCoefficient b
    let g := reverseCoefficient b
    CompletelyMultiplicative v ∧
    (∀ n : ℕ, 0 < n → ‖v n‖ = 1) ∧
    (∀ p : ℕ, p.Prime → v p = if b p = 0 then 1 else b p / (‖b p‖ : ℂ)) ∧
    (∀ n : ℕ, bOdd n = if 2 ∣ n then 0 else b n) ∧
    Multiplicative h ∧ Multiplicative g ∧
    (∀ n : ℕ, 0 < n →
      b n = (∑ d ∈ n.divisors, h d * v (n / d)) ∧
      v n = (∑ d ∈ n.divisors, g d * bOdd (n / d))) ∧
    Summable (fun d : ℕ ↦ (‖h (d + 1)‖ + ‖g (d + 1)‖) / (d + 1 : ℝ)) ∧
    (∀ p j : ℕ, p.Prime → 0 < j →
      h (p ^ j) = b (p ^ j) - v p * b (p ^ (j - 1))) ∧
    (∀ p : ℕ, p.Prime → ‖h p‖ = 1 - ‖b p‖) ∧
    (∀ p j : ℕ, p.Prime → 2 ≤ j → ‖h (p ^ j)‖ ≤ 2) ∧
    (∀ j : ℕ, g (2 ^ j) = v 2 ^ j) ∧
    (∀ p j : ℕ, p.Prime → p ≠ 2 → 0 < j →
      g (p ^ j) = v p ^ j - ∑ i : Fin j, g (p ^ (i : ℕ)) * b (p ^ (j - (i : ℕ)))) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      Summable (fun j : ℕ ↦ ‖g (p ^ (j + 1))‖ / (p : ℝ) ^ (j + 1)) ∧
      (∑' j : ℕ, ‖g (p ^ (j + 1))‖ / (p : ℝ) ^ (j + 1)) ≤
        2 * ((1 - ‖b p‖) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))))

end ShiftLimits.Coding.ConvolutionsSpec
