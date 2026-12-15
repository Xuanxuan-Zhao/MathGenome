import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates

namespace OrdinaryV89.DyadicPrimesSpec

open LocalUniformity.GramSpec (primeBand)

/-- The count of primes in the real half-open interval `(x, 2*x]` for every `x ≥ 3`. -/
def halfOpenStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    c * (x / Real.log x) ≤ ((primeBand x false true).card : ℝ) ∧
    ((primeBand x false true).card : ℝ) ≤ C * (x / Real.log x)

/-- The same two-sided bounds, uniformly for all four endpoint conventions,
for sufficiently large real scales. -/
def allEndpointsStatement : Prop :=
  ∃ c C X : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    ∀ left right : Bool,
      c * (x / Real.log x) ≤ ((primeBand x left right).card : ℝ) ∧
      ((primeBand x left right).card : ℝ) ≤ C * (x / Real.log x)

/-- The companion's two-sided prime count on the closed real interval `[P, 2*P]`. -/
def closedStatement : Prop :=
  LocalUniformity.PrimeEstimatesSpec.dyadicPrimesStatement

end OrdinaryV89.DyadicPrimesSpec
