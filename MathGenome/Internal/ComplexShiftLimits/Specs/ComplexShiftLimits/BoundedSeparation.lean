import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

namespace ComplexShiftLimits.BoundedSeparationSpec

/-- For each common bound on frequency and squared prime distance, the
product of the absolute frequency and the logarithm of the cutoff is bounded. -/
def boundedFrequencySeparationStatement : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x t : ℝ), 3 ≤ x → |t| ≤ C →
      ShiftSpec.delta ⌊x⌋₊ (ShiftSpec.twist t) 1 ≤ C →
      |t| * Real.log x ≤ K

/-- A uniformly bounded squared distance over all prime cutoffs identifies
the frequency. -/
def fixedFrequencyUniquenessStatement : Prop :=
  ∀ t u : ℝ, (∃ C : ℝ, ∀ N : ℕ,
    ShiftSpec.delta N (ShiftSpec.twist t) (ShiftSpec.twist u) ≤ C) → t = u

end ComplexShiftLimits.BoundedSeparationSpec
