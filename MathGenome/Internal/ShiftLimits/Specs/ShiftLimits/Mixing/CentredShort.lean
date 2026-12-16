import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredProjection

namespace ShiftLimits.CentredShortSpec

open OrdinaryV89 (blockGowers)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.CodingModelSpec (Cutoff)
open VaryingRecordsSpec (Model)
open CentredProjectionSpec (removePhase)

/-- The centred short-window estimate, in the unphased or rotated coordinates. -/
def shortWindowsStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
      ∀ (unphase : Bool) (t : Cutoff) (m n : ℕ), 0 < m → m ≤ n →
        let j : Fin k := ⟨0, by omega⟩
        let X := fun y => removePhase unphase j y (CentredSpec.originalReading μ j y)
        let Z := fun y => removePhase unphase j y (CentredSpec.projectedReading A μ j y)
        A.prefixModel.toPrefixData.expectation t
          (fun y => blockGowers s n (fun i => Z (shiftAt A i y)) ^ (2 ^ s : ℕ)) ≤
          C * (A.prefixModel.toPrefixData.expectation t
            (fun y => blockGowers s m (fun i => X (shiftAt A i y))) +
            (m : ℝ) / (n : ℝ))

end ShiftLimits.CentredShortSpec
