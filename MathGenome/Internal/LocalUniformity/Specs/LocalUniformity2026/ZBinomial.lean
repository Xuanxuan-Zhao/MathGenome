import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity.ZBinomialSpec

/-- The sum of the logarithms of the positive rational primes up to (Y). -/
noncomputable def theta (Y : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo Y, Real.log (p : ℝ)

/-- Two-sided linear Chebyshev bounds for all sufficiently large real cutoffs. -/
def thetaBoundsStatement : Prop :=
  ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ 1 < Y₀ ∧
    ∀ Y : ℝ, Y₀ ≤ Y → a * Y ≤ theta Y ∧ theta Y ≤ b * Y

/-- A fixed proportional interval contains at least a constant times (Y/log Y) primes. -/
def primesInProportionalIntervalStatement : Prop :=
  ∃ c₁ c Y₀ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 < c ∧ 1 < Y₀ ∧
    ∀ Y : ℝ, Y₀ ≤ Y →
      c * Y / Real.log Y ≤
        (((primesUpTo Y).filter fun (p : ℕ) => c₁ * Y ≤ (p : ℝ)).card : ℝ)

end LocalUniformity.ZBinomialSpec
