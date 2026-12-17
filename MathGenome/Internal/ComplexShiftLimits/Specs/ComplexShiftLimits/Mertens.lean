import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace ComplexShiftLimits.MertensSpec

/-- The logarithmically weighted prime sum differs from `log x` by a
uniformly bounded error for real `x ≥ 3`. -/
def weightedMertensStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ p ∈ LocalUniformity.primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) -
      Real.log x| ≤ C

/-- A single constant `c₀` gives the reciprocal prime sum estimate at
every real cutoff `x ≥ 3`. -/
def reciprocalMertensStatement : Prop :=
  ∃ c₀ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ p ∈ LocalUniformity.primesUpTo x, 1 / (p : ℝ)) -
      Real.log (Real.log x) - c₀| ≤ C / Real.log x

end ComplexShiftLimits.MertensSpec
