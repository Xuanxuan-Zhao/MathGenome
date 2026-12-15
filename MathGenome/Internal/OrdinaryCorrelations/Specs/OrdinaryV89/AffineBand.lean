import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace OrdinaryV89.AffineBandSpec

open AffineFieldsSpec AffineModelSpec AffinePredictionSpec AffineRecords CodingModelSpec

/-- The order-`k` short-window norm of the first original reading, averaged at cutoff `B`. -/
noncomputable def shortNormMean {k : ℕ} {v : Factors k} (A : Model v) (hk : 2 ≤ k)
    (B : ℕ) (hB : AdmissibleB B) (m : ℕ) : ℝ :=
  A.prefixModel.toPrefixData.expectation
    ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
    (fun y => blockGowers k m (fun i => centralReading ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hk⟩ (shiftAt A i y).val))

/-- The band estimate and its positive lower bound at sufficiently large dyadic cutoffs.
All cutoff expectations refer to the same original model. -/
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

end OrdinaryV89.AffineBandSpec
