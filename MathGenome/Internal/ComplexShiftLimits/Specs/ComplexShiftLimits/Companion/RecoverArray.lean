import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.RecoverArraySpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Factors residueWeight)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open TwoScaleDataSpec

/-- The coefficient reads the time, the residue modulo the weight's period, and
the vector of circle marks from the background. -/
def backgroundMeasurableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} (d : CorrelationData k) {B : ℕ} {P : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d.period B P ν) (q : Nat.Primes) (i : ℕ),
    Measurable[C.background] (fun x => recoveryWeight A d q i x.1)

/-- The larger-prime row recovers the correlation of the decoded readings on
the original prefix. The expectation uses the entire sample law. The offset
is one for the paper's interval and zero for the shared word indexing. -/
def recoverCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    (e : K ≃ᵐ Circle) (A : Model v) (d : CorrelationData k) (P J : ℕ+) (ν : Measure Aux)
    [IsProbabilityMeasure ν] (q : Nat.Primes), q ∈ largePrimes P →
    q.val.Coprime d.period.val → ∀ γ : ℂ,
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * ArrayProjectionSpec.shiftedReading e A j (d.shifts j) y) = γ →
    ∀ offset : ℕ,
    (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1 + (offset : OrdinaryV89.ProfiniteInt)) (fun i =>
      recoveryWeight A d q (offset + i.val) x.1 *
        ∏ j, ArrayProjectionSpec.shiftedProjectedReading e A j
          (((offset + i.val : ℕ) : ℤ) + (q.val : ℤ) * d.shifts j) x.1)
      ∂law A P ν) = ((q.val : ℂ) / (2 * (P.val : ℂ))) * γ

end ComplexShiftLimits.Companion.RecoverArraySpec
