import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.FiniteBlocks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.OrdinaryStructure

namespace ShiftLimits.MultiplicativeBlocksSpec

open ArcSpec GroupingSpec ProcessSpec

/-- The bounded-length empirical test for a fixed completely multiplicative phase. -/
def multiplicativeBlockCriterionStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (f : Phase) (ε : ℝ), 0 < ε →
      ∀ L : ℕ+, ∃ M N₀ : ℕ+, L ≤ M ∧
        ∀ N : ℕ+, N₀ ≤ N → ∃ m : ℕ+, L ≤ m ∧ m ≤ M ∧
          letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
          groupingGap α coefficient (empiricalWordLaw f.circleExtend N (m : ℕ)) ≤
            ε * (m : ℝ)

/-- All conclusions of the finite block theorem, including the stationary
criterion, the arbitrary-sequence criterion, and the multiplicative case. -/
def finiteBlockTheoremStatement : Prop :=
  StationaryBlocksSpec.stationaryBlockGapLimitStatement ∧
  StationaryBlocksSpec.stationaryBlockCriterionStatement ∧
  FiniteBlocksSpec.finiteBlockCriterionStatement ∧
  multiplicativeBlockCriterionStatement

end ShiftLimits.MultiplicativeBlocksSpec
