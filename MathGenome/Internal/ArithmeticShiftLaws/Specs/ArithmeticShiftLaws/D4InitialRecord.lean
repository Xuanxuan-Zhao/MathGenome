import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open MeasureTheory

namespace ArithmeticShiftLaws.D4InitialRecordSpec

open OrdinaryV89.AffineRecords (Factors)
open DAffineDataSpec (Model PositiveRecord reference testField)
open BPrefixModelSpecs (cutoffValue prefixModelValue observableValue)
open BCodingDataSpecs (hasSeedsValue)

/-- MD.4. A finite-valued projected observable is dilation invariant and has
initial weighted codes in every positive choice of units. -/
def initialRecordStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ),
    Measurable[testField A] V → (Set.range V).Finite → (∀ y, |V y| ≤ 1) →
    (∀ a : ℕ+, ∀ᵐ y ∂reference A, V (A.prefixModel.D a y) = V y) ∧
    ∀ B : cutoffValue,
      ∃ (Q : prefixModelValue (PositiveRecord k)) (W : observableValue Q),
        OrdinaryV89.CodingScaleSpec.Rescales A.prefixModel Q B.val B.property ∧
        W.V = V ∧ (∀ a, W.χ a = 1) ∧ hasSeedsValue W

end ArithmeticShiftLaws.D4InitialRecordSpec
