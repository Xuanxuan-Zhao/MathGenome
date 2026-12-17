import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RecoverArray

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.LargePrimeRowsSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Factors residueWeight)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open TwoScaleDataSpec

/-- The large-prime lower bound (lowerpublic), using the same zero-extended
vector word and decoded readings as the simultaneous prediction. -/
def lowerCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (d : CorrelationData k) (B : ℕ)
    (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
    (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
    (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
    (M : ℕ → ℕ+) (γ : ℂ),
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) *
          ArrayProjectionSpec.shiftedReading e A j (d.shifts j) y) = γ →
    Successful e D M →
    ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelation d (D n)‖) atTop

end ComplexShiftLimits.Companion.LargePrimeRowsSpec
