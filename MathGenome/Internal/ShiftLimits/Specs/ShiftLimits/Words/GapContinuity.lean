import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.RandomGrouping
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcCoupling
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter
open scoped Topology

namespace ShiftLimits.GapContinuitySpec

open ArcSpec ArcCouplingSpec GroupingSpec

/-- Transferring the assigned word across a coupling bounds the change of the
optimal cost by the binary correction cost. -/
def groupingInfimumCouplingStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ P : ProbabilityMeasure (CircleWord m × CircleWord m),
      meanAngularDistance P < 1 / 4 →
      |groupingInfimum α coefficient (P.map Prod.fst) -
        groupingInfimum α coefficient (P.map Prod.snd)| ≤
        (m : ℝ) * EntropySpec.binaryEntropy (2 * meanAngularDistance P)

/-- Near a word law in the weak topology, couplings with that law can have
arbitrarily small mean angular cost. -/
def eventuallyAngularCouplingStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (W : ProbabilityMeasure (CircleWord m)) {ε : ℝ}, 0 < ε →
    ∀ᶠ W' in 𝓝 W, ∃ P : ProbabilityMeasure (CircleWord m × CircleWord m),
      P.map Prod.fst = W ∧ P.map Prod.snd = W' ∧ meanAngularDistance P < ε

/-- At fixed positive word length the grouping gap is weakly continuous. -/
def continuousGroupingGapStatement : Prop :=
  ∀ {m : ℕ} [NeZero m] (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    Continuous (groupingGap (m := m) α coefficient)

end ShiftLimits.GapContinuitySpec
