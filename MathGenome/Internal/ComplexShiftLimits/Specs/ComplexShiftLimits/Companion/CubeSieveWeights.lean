import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveDensity

open scoped BigOperators

namespace ComplexShiftLimits.Companion.CubeSieveWeightsSpec

open CubeSieveDensitySpec

/-- Normalized Selberg coefficients for the cube sieve and its original cutoff. -/
def weightsStatement : Prop :=
  ∀ s P : ℕ, 2 ≤ s → 0 < P →
    0 < truncatedValue s P ∧
      ∃ α : ℕ → ℝ, α 1 = 1 ∧
        (∀ a, a ∉ moduliValue s P → α a = 0) ∧
        (∀ a, |α a| ≤ (a : ℝ)) ∧
        (∑ a ∈ moduliValue s P, ∑ b ∈ moduliValue s P,
          α a * α b * densityValue s (a.lcm b)) = (truncatedValue s P)⁻¹

end ComplexShiftLimits.Companion.CubeSieveWeightsSpec
