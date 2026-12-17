import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DTwoScaleData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ArithmeticShiftLaws.DLargeRowsSpec

open OrdinaryV89 (K ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors PositiveRecord positiveRepresentative residueWeight)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open ComplexShiftLimits.Companion.ArrayProjectionSpec (shiftedReading shiftedProjectedReading)
open DTwoScaleDataSpec

noncomputable section

variable {k : ℕ} {v : Factors k}

/-- The coefficient at site `i`, using the weight of the zero residue when the period is one. -/
def coefficientValue (A : Model v) (d : CorrelationData k)
    (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : ℂ :=
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  if A.prefixModel.u y ≤ (q.val : ℝ) / 4 then
    d.weight (positiveRepresentative d.period
      ((q.val : ZMod d.period.val)⁻¹ *
        ProfiniteInt.residue d.period.val (A.prefixModel.z y + (i : ProfiniteInt)))) *
      ∏ j, conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
  else 0

/-- The original correlation before projection, at the quarter prefix. -/
def quarterCorrelation (e : K ≃ᵐ Circle) (A : Model v) (d : CorrelationData k) : ℂ :=
  A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
    (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
      ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (d.shifts j) y)

/-- The unmarked full mean for the shared zero-based indexing of the predicted word. -/
def fullCorrelationValue {Aux : Type} [MeasurableSpace Aux] {A : Model v}
    (d : CorrelationData k) {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d.period B P J ν) : ℂ :=
  ∫ x, primeMean ℂ (largePrimes P) (fun q =>
    intervalMean ℂ P J (fun i => coefficientValue A d q i.val x.1 *
      ∏ j, zeroExtendWord (word D x j) ((i.val : ℤ) + (q.val : ℤ) * d.shifts j)))
    ∂law A P ν

/-- Expected mean of the indicated powers of the order-`k` norms on complete first-component blocks. -/
def blockMomentValue {Aux : Type} [MeasurableSpace Aux] {A : Model v}
    {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (r : ℕ) : ℝ :=
  ∫ x, (∑ b : Fin J.val,
    ACubeDataSpec.blockGowersValue k P.val (zeroExtendWord (firstBlock D hk x b)) ^ r) /
      (J.val : ℝ) ∂law A P ν

abbrev coefficientType := type_of% @coefficientValue
abbrev fullCorrelationType := type_of% @fullCorrelationValue
abbrev blockMomentType := type_of% @blockMomentValue

def coefficientPeriodOneStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k),
    d.period = 1 → ∀ (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k),
    coefficientValue A d q i y =
      if A.prefixModel.u y ≤ (q.val : ℝ) / 4 then
        d.weight 1 * ∏ j, conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val)
      else 0

/-- A finite disk word of the given period can be used directly as the correlation weight.
The weight is the same for the decoded affine prefix law and for row recovery. -/
def periodicWeightStatement : Prop :=
  ∀ {k : ℕ} {d₀ : ℕ+} (h : Fin k → ℤ) (ψ : AArrayDataSpec.PeriodicWeight d₀),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ d : CorrelationData k, d.shifts = h ∧ d.period = d₀ ∧
      (∀ n, d.weight n = AArrayDataSpec.weightAt ψ (n : ℤ)) ∧
      ∀ z : ProfiniteInt, residueWeight d.weight d.period z = DAffineDataSpec.periodicResidueWeight ψ z

def backgroundMeasurableStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux] {A : Model v}
    (d : CorrelationData k) {B : ℕ} {P : ℕ+} {ν : Measure Aux}
    (C : PredictionContext A d.period B P ν) (q : Nat.Primes) (i : ℕ),
    Measurable[C.background] (fun x => coefficientValue A d q i x.1)

/-- Offset one gives the source's sites `1,…,PJ`. Offset zero gives the shared indexing. -/
def recoverCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    (e : K ≃ᵐ Circle) (A : Model v) (d : CorrelationData k) (P J : ℕ+) (ν : Measure Aux)
    [IsProbabilityMeasure ν] (q : Nat.Primes), q ∈ largePrimes P →
    q.val.Coprime d.period.val → ∀ γ : ℂ, quarterCorrelation e A d = γ →
    ∀ offset : ℕ,
    (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1 + (offset : ProfiniteInt)) (fun i =>
      coefficientValue A d q (offset + i.val) x.1 *
        ∏ j, shiftedProjectedReading e A j
          (((offset + i.val : ℕ) : ℤ) + (q.val : ℤ) * d.shifts j) x.1)
      ∂law A P ν) = ((q.val : ℂ) / (2 * (P.val : ℂ))) * γ

def lowerCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (d : CorrelationData k) (B : ℕ)
    (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
    (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
    (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
    (M : ℕ → ℕ+) (γ : ℂ),
    quarterCorrelation e A d = γ → Successful e D M →
    ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelationValue d (D n)‖) atTop

/-- The constant and scale threshold are chosen before the prediction, weight, and separation. -/
def largePrimeBlocksStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℤ) (d₀ : ℕ+),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ (C : ℝ) (P₀ : ℕ), 0 < C ∧
      ∀ {v : Factors k} (A : Model v) (d : CorrelationData k),
        d.shifts = h → d.period = d₀ →
        (∀ {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
          (D : VectorPrediction A d.period B P J ν), P₀ ≤ P.val →
          ‖fullCorrelationValue d D‖ ≤ C * blockMomentValue D (by omega : 0 < k) 1) ∧
        ∀ {B : ℕ} {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
          {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
          (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n)) (γ : ℂ),
          γ ≠ 0 → Tendsto (fun n => (P n).val) atTop atTop →
          ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelationValue d (D n)‖) atTop →
          0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
          (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
            liminf (fun n => blockMomentValue (D n) (by omega : 0 < k) (2 ^ k)) atTop

/-- The positive lower bound on the cube moment for every successful prediction sequence. -/
def denseStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℤ) (d₀ : ℕ+),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ (C : ℝ) (P₀ : ℕ), 0 < C ∧
      ∀ {v : Factors k} (A : Model v) (d : CorrelationData k),
        d.shifts = h → d.period = d₀ →
        (∀ {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
          (D : VectorPrediction A d.period B P J ν), P₀ ≤ P.val →
          ‖fullCorrelationValue d D‖ ≤ C * blockMomentValue D (by omega : 0 < k) 1) ∧
        ∀ (e : K ≃ᵐ Circle) {B : ℕ} {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
          {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
          (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n)) (M : ℕ → ℕ+) (γ : ℂ),
          quarterCorrelation e A d = γ → γ ≠ 0 → Successful e D M →
          0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
          (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
            liminf (fun n => blockMomentValue (D n) (by omega : 0 < k) (2 ^ k)) atTop

end

end ArithmeticShiftLaws.DLargeRowsSpec
