import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure
import Mathlib.Topology.Order.LiminfLimsup

open Filter
open scoped Topology

namespace ShiftLimits.StationaryBlocksSpec

open ArcSpec GroupingSpec ProcessSpec StructureSpec

/-- The normalized finite-word gap, indexed by positive word lengths. -/
noncomputable def normalizedGap (α coefficient : ℝ) (X : ProcessLaw Circle) (m : ℕ+) : ℝ :=
  letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  groupingGap α coefficient (wordLaw (m : ℕ) X) / (m : ℝ)

/-- The normalized finite-word gap has a real limit for every stationary circle process. -/
def stationaryBlockGapLimitStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (X : ProcessLaw Circle), Stationary X →
      ∃ L : ℝ, Tendsto (normalizedGap α coefficient X) atTop (𝓝 L)

/-- The finite block criterion, with coefficient two or any fixed coefficient greater than one. -/
def stationaryBlockCriterionStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (X : ProcessLaw Circle), Stationary X →
      (HasNoiseRepresentation X ↔ liminf (normalizedGap α coefficient X) atTop = 0)

end ShiftLimits.StationaryBlocksSpec
