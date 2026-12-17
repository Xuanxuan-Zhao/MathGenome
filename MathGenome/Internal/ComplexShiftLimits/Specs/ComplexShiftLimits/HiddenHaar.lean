import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerLift

open Filter
open scoped Topology

namespace ComplexShiftLimits.HiddenHaarSpec

open ShiftSpec DecisionDataSpec PowerIndexSpec

/-- The very same cutoffs support the bounded approximation, the decisions,
and the ordinary process limit with the prescribed observed index. -/
def prescribedIndexStatement : Prop :=
  ∀ r : ℕ, ∃ (f : Phase) (N : ℕ → Positive) (t : ℕ → ℝ) (X : ProcessLaw Circle),
    StrictMono N ∧
    IsSimultaneousPowerDecision f N ∧
    (∃ h : (decidedPowers f N).Nonempty, firstDecidedPower f N h = 1) ∧
    Tendsto (fun j => t j / ((N j : ℕ) : ℝ)) atTop (𝓝 1) ∧
    (∀ j, t j ≤ ((N j : ℕ) : ℝ)) ∧
    (∃ C : ℝ, ∀ j, delta (N j : ℕ) f (twist (t j)) ≤ C) ∧
    IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N X ∧
    powerIndex X = r

def iidHaarStatement : Prop :=
  ∃ (f : Phase) (N : ℕ → Positive) (t : ℕ → ℝ),
    StrictMono N ∧
    Tendsto (fun j => t j / ((N j : ℕ) : ℝ)) atTop (𝓝 1) ∧
    (∀ j, t j ≤ ((N j : ℕ) : ℝ)) ∧
    (∃ C : ℝ, ∀ j, delta (N j : ℕ) f (twist (t j)) ≤ C) ∧
    IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N
      (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar)

end ComplexShiftLimits.HiddenHaarSpec
