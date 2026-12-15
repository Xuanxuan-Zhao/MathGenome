import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReference

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.AffineReplaceSpec

open AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec

noncomputable section

/-- Equation (zeroresponse) at every positive prefix cutoff. -/
def replacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff) (j : Fin k)
    (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => (centralReading j y.val - projectedReading A j y) * F y) = 0

/-- The same replacement for a conjugated reading. -/
def conjugateReplacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff) (j : Fin k)
    (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => conj (centralReading j y.val - projectedReading A j y) * F y) = 0

/-- Equation (projected-product), retaining the periodic weight and circle phases. -/
def projectedCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k) (γ : ℂ),
    correlation A d = γ →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => residueWeight d.weight d.period y.val.2.1 *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedProjectedReading A j (d.shifts j) y) = γ

end
end OrdinaryV89.AffineReplaceSpec
