import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping

open MeasureTheory

namespace ShiftLimits.RandomGroupingSpec

/-- Allowing a finitely supported randomized assignment of phase words leaves
the infimum of the grouping cost unchanged. -/
def randomizedGroupingInfimumEqStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (α coefficient : ℝ),
    ArcSpec.IsArcLength α → 1 < coefficient →
    ∀ W : ProbabilityMeasure (GroupingSpec.CircleWord m),
      GroupingSpec.randomizedGroupingInfimum α coefficient W =
        GroupingSpec.groupingInfimum α coefficient W

end ShiftLimits.RandomGroupingSpec
