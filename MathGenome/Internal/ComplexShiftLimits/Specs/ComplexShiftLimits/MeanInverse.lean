import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open scoped BigOperators

namespace ComplexShiftLimits.MeanInverseSpec

/-- A large prefix sum of a completely multiplicative phase forces a
bounded-frequency twist at bounded squared prime distance. The bound is
uniform in both the positive cutoff and the phase. -/
def meanInverseStatement : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ (N : ℕ), 0 < N → ∀ v : ShiftSpec.Phase,
      δ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 N, (v n : ℂ)‖ →
        ∃ t : ℝ, |t| ≤ C ∧ ShiftSpec.delta N v (ShiftSpec.twist t) ≤ C

end ComplexShiftLimits.MeanInverseSpec
