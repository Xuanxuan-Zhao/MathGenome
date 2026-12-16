import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping

open Filter
open scoped Topology

namespace ShiftLimits.GapLimitSpec

open ProcessSpec ArcSpec GroupingSpec

/-- The normalized deterministic grouping gap of a stationary process tends to the
infimum of the normalized deterministic costs minus the arc entropy rate. -/
def groupingGapLimitStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (μ : ProcessLaw Circle), Stationary μ →
      Tendsto
        (fun n : ℕ => groupingGap α coefficient (wordLaw (n + 1) μ) / (n + 1 : ℕ))
        atTop
        (𝓝 ((⨅ m : ℕ+, groupingInfimum α coefficient (wordLaw (m : ℕ) μ) / (m : ℕ)) -
          arcEntropyRate α μ))

end ShiftLimits.GapLimitSpec
