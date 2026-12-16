import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open Filter
open scoped Topology

namespace ShiftLimits.StructureGapSpec

/-- The forward direction of the finite block criterion, for any fixed
coefficient greater than one. The positive length index carries
the cofinal order of positive word lengths. -/
def structureGapLimitStatement : Prop :=
  ∀ (α coefficient : ℝ), ArcSpec.IsArcLength α → 1 < coefficient →
    ∀ {X Y : ProcessSpec.ProcessLaw Circle} {ν : MeasureTheory.ProbabilityMeasure Circle},
      StructureSpec.IsNoiseRepresentation X Y ν →
      Tendsto (fun m : ℕ+ =>
        letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
        GroupingSpec.groupingGap α coefficient (ProcessSpec.wordLaw (m : ℕ) X) / (m : ℝ))
        atTop (𝓝 0)

end ShiftLimits.StructureGapSpec
