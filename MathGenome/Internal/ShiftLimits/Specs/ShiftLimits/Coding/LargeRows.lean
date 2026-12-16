import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeBlocks

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace ShiftLimits.Coding.LargeRowsSpec

open OrdinaryV89
open AffineRecords AffineModelSpec AffinePredictionSpec AffineFieldsSpec
open AffineLargeCorrelationSpec AffineLargeBlocksSpec

noncomputable section

def recoveryWeightType :=
  ∀ {k : ℕ} {v : Factors k},
    Model v → CorrelationData k → Nat.Primes → ℕ → PositiveRecord k → ℂ

/-- The representative of residue zero is the positive period, so the periodic
extension reads the weight at that period even for `d₀ = 1`. -/
def recoveryWeightValue : recoveryWeightType :=
  fun {_} {v} A d q i y =>
    letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
    if A.prefixModel.u y ≤ (q.val : ℝ) / 4 then
      d.weight (positiveRepresentative d.period
        ((q.val : ZMod d.period.val)⁻¹ *
          ProfiniteInt.residue d.period.val (A.prefixModel.z y + (i : ProfiniteInt)))) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
    else 0

/-- With period one the weight on the only residue is the value at one. -/
def periodOneStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k),
    d.period.val = 1 → ∀ (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k),
      recoveryWeightValue A d q i y =
        if A.prefixModel.u y ≤ (q.val : ℝ) / 4 then
          d.weight 1 * ∏ j, conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
        else 0

/-- Every coefficient is readable from the background alone. -/
def backgroundMeasurableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} (d : CorrelationData k) {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d.period B P ν) (q : Nat.Primes) (i : Fin (P * J).val),
    Measurable[C.background] (fun x => recoveryWeightValue A d q i.val x.1)

/-- The expected starred row under the original sample law at cutoff `P/2`. -/
def recoverCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    (A : Model v) (d : CorrelationData k) (P J : ℕ+) (ν : Measure Aux)
    [IsProbabilityMeasure ν] (q : Nat.Primes),
    q ∈ largePrimes P → q.val.Coprime d.period.val →
    ∀ γ : ℂ, correlation A d = γ →
      (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1) (fun i =>
        recoveryWeightValue A d q i.val x.1 *
          ∏ j, shiftedProjectedReading A j ((i.val : ℤ) + (q.val : ℤ) * d.shifts j) x.1)
        ∂law A P ν) = ((q.val : ℂ) / (2 * (P.val : ℂ))) * γ

/-- The full interval average retains at least half the correlation in the
limit inferior along every simultaneous prediction sequence. -/
def lowerCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k) (B : ℕ),
    AdmissibleB B →
    ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
      (M : ℕ → ℕ+) (γ : ℂ),
      correlation A d = γ →
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (D n).context x).card ≤ (M n).val) →
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
      Tendsto (fun n => combinedError (D n)) atTop (𝓝 0) →
      ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelation d (D n)‖) atTop

/-- The eventual order-`k` block bound and its power-mean consequence use
one constant for every fixed dyadic separation. -/
def largeBlocksStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℤ) (d₀ : ℕ+),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ (C : ℝ) (P₀ : ℕ), 0 < C ∧
      ∀ {v : Factors k} (A : Model v) (d : CorrelationData k),
        d.shifts = h → d.period = d₀ →
        (∀ {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
          (D : VectorPrediction A d.period B P J ν), P₀ ≤ P.val →
          ‖fullCorrelation d D‖ ≤ C * blockMoment D (by omega : 0 < k) 1) ∧
        ∀ (B : ℕ), AdmissibleB B →
          ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
            (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
            (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
            (M : ℕ → ℕ+) (γ : ℂ),
            correlation A d = γ → γ ≠ 0 →
            Tendsto (fun n => (P n).val) atTop atTop →
            Tendsto (fun n => (J n).val) atTop atTop →
            (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
              (conditionalMessageSupport (D n).context x).card ≤ (M n).val) →
            Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
            Tendsto (fun n => combinedError (D n)) atTop (𝓝 0) →
            0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
              (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
                liminf (fun n => blockMoment (D n) (by omega : 0 < k) (2 ^ k)) atTop

end

end ShiftLimits.Coding.LargeRowsSpec
