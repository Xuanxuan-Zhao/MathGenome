import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.StationaryBlocks

namespace ShiftLimits.FiniteBlocksSpec

open ArcSpec GroupingSpec ProcessSpec StructureSpec

/-- The bounded-length empirical block test characterizes when all ordinary shift
limits of a fixed circle-valued sequence admit the noise representation. -/
def finiteBlockCriterionStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ a : ℕ+ → Circle,
      (∀ X : ProcessLaw Circle, IsOrdinaryShiftLimit (circleRow a) X →
        HasNoiseRepresentation X) ↔
      (∀ ε : ℝ, 0 < ε → ∀ L : ℕ+, ∃ M N₀ : ℕ+, L ≤ M ∧
        ∀ N : ℕ+, N₀ ≤ N → ∃ m : ℕ+, L ≤ m ∧ m ≤ M ∧
          letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
          groupingGap α coefficient (empiricalWordLaw (circleRow a) N (m : ℕ)) ≤
            ε * (m : ℝ))

end ShiftLimits.FiniteBlocksSpec
