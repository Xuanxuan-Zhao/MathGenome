import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators
open LocalUniformity (primesUpTo)

namespace ArithmeticShiftLaws.BPrimeRangesSpec

/-- Uniform two-sided bounds for the number of primes in `(x, 2x]`. -/
def dyadicPrimeCountStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    let count : ℝ := ((primesUpTo (2 * x)).filter (fun p : ℕ => x < (p : ℝ))).card
    c * (x / Real.log x) ≤ count ∧ count ≤ C * (x / Real.log x)

/-- The reciprocal prime sum over `(x, y]` with a uniform error bound. -/
def reciprocalPrimeIntervalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
    |(∑ p ∈ (primesUpTo y).filter (fun p : ℕ => x < (p : ℝ)), 1 / (p : ℝ)) -
      Real.log (Real.log y / Real.log x)| ≤ C / Real.log x

end ArithmeticShiftLaws.BPrimeRangesSpec
