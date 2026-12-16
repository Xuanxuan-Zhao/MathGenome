import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace ShiftLimits.Coding.ShortSpec

open OrdinaryV89 AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec

/-- Lemma 27.2. The constant depends only on the cube order. The power is taken
before averaging under the prefix law, and both words use zero-based windows. -/
def shortWindowsStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} {v : Factors (k + 1)} (A : Model v) (t : Cutoff) (m n : ℕ),
      0 < m → m ≤ n →
      A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowers s n (fun i => shiftedProjectedReading A 0 i y) ^ (2 ^ s : ℕ)) ≤
      C * (A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowers s m (fun i => centralReading 0 (shiftAt A i y).val)) +
        (m : ℝ) / (n : ℝ))

end ShiftLimits.Coding.ShortSpec
