import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveDensity

namespace ComplexShiftLimits.Companion.CubeSieveMassSpec

/-- The truncated sieve mass has a positive lower bound of order
`(log L)^(2^s)` for fixed cube dimension and sufficiently large integer `P`,
where `L = P^(1/10)`. The truncation uses the integer floor of `L`. -/
def truncatedMassStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ,
    ∀ P : ℕ, P₀ ≤ P →
      c * (Real.log ((P : ℝ) ^ (1 / 10 : ℝ))) ^ (2 ^ s : ℕ) ≤
        CubeSieveDensitySpec.truncatedValue s P

end ComplexShiftLimits.Companion.CubeSieveMassSpec
