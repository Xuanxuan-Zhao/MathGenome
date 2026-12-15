import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReplace

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.AffineRecoverSpec

open AffineRecords AffineModelSpec AffinePredictionSpec AffineFieldsSpec

noncomputable section

/-- The coefficient in (recovergamma), expressed using the positive representative
of the divided residue. This reads the periodic weight at (d_0) for residue zero,
including the sole class for period one. -/
def recoveryWeight {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k)
    (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : ℂ :=
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  if A.prefixModel.u y ≤ (q.val : ℝ) / 4 then
    d.weight (positiveRepresentative d.period
      ((q.val : ZMod d.period.val)⁻¹ *
        ProfiniteInt.residue d.period.val (A.prefixModel.z y + (i : ProfiniteInt)))) *
      ∏ j, conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
  else 0

def recoveryWeightType := ∀ {k : ℕ} {v : Factors k}, Model v → CorrelationData k →
  Nat.Primes → ℕ → PositiveRecord k → ℂ

/-- The coefficient array is measurable in the background field. -/
def backgroundMeasurableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} (d : CorrelationData k) {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d.period B P ν) (q : Nat.Primes) (i : Fin (P * J).val),
    Measurable[C.background] (fun x => recoveryWeight A d q i.val x.1)

/-- The expected starred row of the original projected readings retains the
ordinary correlation at cutoff (1/4). -/
def recoverCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    (A : Model v) (d : CorrelationData k) (P J : ℕ+) (ν : Measure Aux)
    [IsProbabilityMeasure ν] (q : Nat.Primes), q ∈ largePrimes P →
    q.val.Coprime d.period.val → ∀ γ : ℂ, correlation A d = γ →
    (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1) (fun i =>
      recoveryWeight A d q i.val x.1 *
        ∏ j, shiftedProjectedReading A j ((i.val : ℤ) + (q.val : ℤ) * d.shifts j) x.1)
      ∂law A P ν) = ((q.val : ℂ) / (2 * (P.val : ℂ))) * γ

end

end OrdinaryV89.AffineRecoverSpec
