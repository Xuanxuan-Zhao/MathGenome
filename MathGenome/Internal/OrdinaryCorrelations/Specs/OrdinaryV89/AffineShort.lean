import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace OrdinaryV89.AffineShortSpec

open AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec

/-- Lemma 19.2. The first projected reading on the long block is controlled by
the first original reading on the short block, uniformly in the cutoff and model. -/
def shortWindowsStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} {v : Factors (k + 1)} (A : Model v) (t : Cutoff) (m n : ℕ),
      0 < m → m ≤ n →
      A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowers s n (fun i => shiftedProjectedReading A 0 i y) ^ (2 ^ s : ℕ)) ≤
      C * (A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowers s m (fun i => centralReading 0 (shiftAt A i y).val)) +
        (m : ℝ) / (n : ℝ))

end OrdinaryV89.AffineShortSpec
