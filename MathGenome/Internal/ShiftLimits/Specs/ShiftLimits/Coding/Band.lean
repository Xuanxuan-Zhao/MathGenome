import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineBand

namespace ShiftLimits.Coding.BandSpec

open OrdinaryV89.AffineBandSpec (shortNormMean)
open OrdinaryV89.AffineModelSpec (CorrelationData Model correlation)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB)
open OrdinaryV89.AffineRecords (Factors)

/-- The §28 band estimate and its lower bound at sufficiently large dyadic cutoffs.
The constants (C₁,C₂) depend only on the order. The same model and the same
positive (c) are used for every admissible cutoff and window length. -/
def bandStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {v : Factors k} (A : Model v) (d : CorrelationData k) (γ : ℂ),
      correlation A d = γ → γ ≠ 0 →
      ∃ c : ℝ, 0 < c ∧
        (∀ (B : ℕ) (hB : AdmissibleB B) (m : ℕ), 0 < m → 4 * m ≤ B →
          c ≤ C₁ * (4 * shortNormMean A hk B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^
            ((2 ^ k : ℝ)⁻¹)) ∧
        let δ := (c / C₁) ^ (2 ^ k : ℕ)
        ∀ (B : ℕ) (hB : AdmissibleB B) (m : ℕ), 0 < m → 4 * m ≤ B →
          2 * C₂ * (m : ℝ) / δ ≤ (B : ℝ) → δ / 8 ≤ shortNormMean A hk B hB m

end ShiftLimits.Coding.BandSpec
