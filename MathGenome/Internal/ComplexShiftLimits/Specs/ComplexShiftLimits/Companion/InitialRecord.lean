import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData

open MeasureTheory

namespace ComplexShiftLimits.Companion.InitialRecordSpec

open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (Cutoff PrefixModel)
open ArrayProjectionSpec (reference testField)

/-- Companion Theorem 19.1. Every finite-valued real observable in the
projected-test field is dilation invariant. At every positive change of units
it has the initial weighted codes of Section 3, with all signs equal to one. -/
def initialRecordStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ),
    Measurable[testField A] V → (Set.range V).Finite → (∀ y, |V y| ≤ 1) →
    (∀ a : ℕ+, ∀ᵐ y ∂reference A, V (A.prefixModel.D a y) = V y) ∧
    ∀ B : Cutoff,
      ∃ (Q : PrefixModel (PositiveRecord k)) (W : OrdinaryV89.CodingObservableSpec.Observable Q),
        OrdinaryV89.CodingScaleSpec.Rescales A.prefixModel Q B.val B.property ∧
        W.V = V ∧ (∀ a, W.χ a = 1) ∧ InitialCodeDataSpec.hasSeedsValue W

end ComplexShiftLimits.Companion.InitialRecordSpec
