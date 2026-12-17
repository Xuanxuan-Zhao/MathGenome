import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DTwoScaleData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePhaseAverage

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.DPhaseAverageSpec

open DTwoScaleDataSpec
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.AffinePhaseAverageSpec (Arrays primeFamily)

/-- The expected norm of the mean row discrepancy tends to zero for either
prime family (equation (phasefinal)). For each hypothetical message, the array
is measurable in the background. The bound applies to the actual array. -/
def phaseAverageStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ), AdmissibleB B →
    ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (C : ∀ n, PredictionContext A d₀ B (P n) (ν n))
      (F : ∀ n, Arrays (C n) (J n)) (M : ℕ → ℕ+),
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (C n) x).card ≤ (M n).val) →
      Tendsto (fun n => messageRate (P n) (M n)) atTop (𝓝 0) →
      ∀ large : Bool,
      (∃ R : ℝ, ∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        ∀ p ∈ primeFamily B (P n) large, ∀ i,
          ‖(F n).value ((C n).message x) x p i‖ ≤ R) →
      Tendsto (fun n =>
        ∫ x, ‖primeMean ℂ (primeFamily B (P n) large) (fun p =>
          rowMean ℂ (P n) (J n) p (A.prefixModel.z x.1)
              ((F n).value ((C n).message x) x p) -
            intervalMean ℂ (P n) (J n) ((F n).value ((C n).message x) x p))‖
          ∂law A (P n) (ν n)) atTop (𝓝 0)

end ArithmeticShiftLaws.DPhaseAverageSpec
