import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Centred

namespace ShiftLimits.CentredBandSpec

open VaryingRecordsSpec (Model)
open CentredSpec (correlation shortNormMean)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB)

/-- A nonzero centred correlation forces a uniform lower bound on the
short-window estimate over all dyadic cutoffs. -/
def bandStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
      ∀ (h : Fin k → ℤ), Function.Injective h →
        (∀ j : Fin k, j.val = 0 → h j = 0) →
        correlation A μ h ≠ 0 →
        ∃ c : ℝ, 0 < c ∧
          ∀ (B : ℕ) (hB : AdmissibleB B) (m : ℕ), 0 < m → 4 * m ≤ B →
            c ≤ C₁ * (4 * shortNormMean A μ B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^
              ((2 ^ k : ℝ)⁻¹)

end ShiftLimits.CentredBandSpec
