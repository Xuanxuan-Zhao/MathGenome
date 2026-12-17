import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators
open LocalUniformity (primesUpTo)

namespace ComplexShiftLimits.Companion.PrimeRangesSpec

/-- The number of primes in `(x, 2x]` is uniformly comparable to `x / log x`. -/
def dyadicPrimeCountStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    c * (x / Real.log x) ≤ ((primesUpTo (2 * x) \ primesUpTo x).card : ℝ) ∧
    ((primesUpTo (2 * x) \ primesUpTo x).card : ℝ) ≤ C * (x / Real.log x)

/-- The reciprocal sum over `(x, y]` has error bounded uniformly in both real endpoints. -/
def reciprocalPrimeIntervalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
    |(∑ p ∈ primesUpTo y \ primesUpTo x, (p : ℝ)⁻¹) -
      Real.log (Real.log y / Real.log x)| ≤ C / Real.log x

/-- The sum of `log p / p` over primes up to a real cutoff differs from its logarithm
by a uniformly bounded amount. -/
def weightedMertensStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ C

end ComplexShiftLimits.Companion.PrimeRangesSpec
