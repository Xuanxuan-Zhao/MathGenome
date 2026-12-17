import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RowPredictions

namespace ArithmeticShiftLaws.CLongPredictionSpecs

open Filter OrdinaryV89 ComplexShiftLimits.Companion
open CodingCodeSpec CodingCommonWeightSpec CodingIndividualSpec CodingModelSpec
open CodingObservableSpec CodingPhaseSpec CodingTableSpec CodingTestsSpec
open scoped Topology

universe u

/-- Refine the conditional pair by the first sample's test-prime phase. -/
def thirdCouplingStatement : Prop := RowPredictionsSpec.thirdCouplingStatement.{u}

/-- The two pair projections, in the order (1,2) and (3,2), preserve the original law. -/
def thirdPairLawsStatement : Prop := RowPredictionsSpec.thirdPairLawsStatement.{u}

/-- The first and third samples share the full dilated row eventually along the code sequence. -/
def thirdSharesRowStatement : Prop := RowPredictionsSpec.thirdSharesRowStatement.{u}

/-- For each allowed row step, one readable bounded prediction works with both
other families' weights in the random table mean. -/
def individualStatement : Prop := CodingIndividualSpec.individualStatement.{u}

/-- The table can be chosen simultaneously for all families, dilates, and weights. -/
def selectedStatement : Prop := CodingIndividualSpec.selectedStatement.{u}

/-- There is one readable bounded word for both families and all allowed dilates. -/
def commonStatement : Prop := CodingCommonWeightSpec.commonStatement.{u}

/-- The common word may use the same tables as any simultaneous selection of
individual predictions with the required weighted errors. -/
def commonOnSelectedTablesStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
      absoluteCode O L κ →
    ∀ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → Table κ (length n).val)
      (f : ∀ n (h : n₀ ≤ n), Predictions (a n h) B E Ω),
      (∀ n h, Admissible O hκ (f n h)) →
      (∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily), r.1 ≠ A' →
        Tendsto (fun n => if h : n₀ ≤ n then
          predictionError (L n) O (a n h) B r hd A' (f n h) else 0) atTop (𝓝 0)) →
      ∃ g : ∀ n (h : n₀ ≤ n), Word (a n h) Ω,
        (∀ n h, ReadableWord O (a n h) hκ (g n h) ∧ ∀ y i, |g n h y i| ≤ 1) ∧
        ∀ (A : TestFamily), A ≠ .tst → ∀ (d : ℕ+), d.val ∈ testDilates E A →
          Tendsto (fun n => if h : n₀ ≤ n then
            commonError (L n) O (a n h) B A d (g n h) else 0) atTop (𝓝 0)

end ArithmeticShiftLaws.CLongPredictionSpecs
