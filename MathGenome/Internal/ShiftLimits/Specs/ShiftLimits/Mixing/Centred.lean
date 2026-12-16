import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeBlocks
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace ShiftLimits.CentredSpec

open OrdinaryV89 (blockGowers)
open OrdinaryV89.AffineRecords (PositiveRecord centralReading)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffineModelSpec (CorrelationData)
open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffinePublicSpec (Prediction)
open ShiftLimits.VaryingRecordsSpec (Model)

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k}

/-- Subtract the centre in the rotated coordinates of the first letter. -/
def centreValue (μ : ℂ) (j : Fin k) (ζ w : ℂ) : ℂ :=
  if j.val = 0 then (w - μ * ζ) / 2 else w

/-- The original readings with the first component centred. -/
def originalReading (μ : ℂ) (j : Fin k) (y : PositiveRecord k) : ℂ :=
  centreValue μ j (y.val.2.2.1 j : ℂ) (centralReading j y.val)

/-- Centre the first projected reading with the same scalar and phase. -/
def projectedReading (A : Model k hk) (μ : ℂ) (j : Fin k) (y : PositiveRecord k) : ℂ :=
  centreValue μ j (y.val.2.2.1 j : ℂ)
    (OrdinaryV89.AffineFieldsSpec.projectedReading A j y)

/-- Distinct normalized shifts with period and weight both equal to one. -/
def correlationData (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0) : CorrelationData k where
  shifts := h
  distinct := hh
  first_zero := h₀
  weight := fun _ => 1
  oneBounded := by intro n; simp
  period := 1
  periodic := by intros; rfl

/-- Unphase each centred original reading at its designated shift. -/
def correlation (A : Model k hk) (μ : ℂ) (h : Fin k → ℤ) : ℂ :=
  A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩ fun y =>
    ∏ j : Fin k, conj (y.val.2.2.1 j : ℂ) * originalReading μ j (shiftAt A (h j) y)

/-- Average the order-`k` short-window norm of the first centred original letter.
The circle phase is fixed throughout each window. -/
def shortNormMean (A : Model k hk) (μ : ℂ) (B : ℕ) (hB : AdmissibleB B) (m : ℕ) : ℝ :=
  A.prefixModel.toPrefixData.expectation
    ⟨(B : ℝ), Nat.cast_pos.mpr (by have := hB.1; omega)⟩ fun y =>
    blockGowers k m (fun i => originalReading μ ⟨0, by omega⟩ (shiftAt A i y))

variable {A : Model k hk} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux]
  {ν : Measure Aux}

/-- Centre each hypothetical decoded word using the phase in the background.
Both prime families continue to use the original context and message. -/
def centrePrediction (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν) :
    VectorPrediction A d₀ B P J ν where
  context := D.context
  decode m x j i := centreValue μ j (x.1.val.2.2.1 j : ℂ) (D.decode m x j i)
  decode_measurable := by
    intro m j i
    have hζ : Measurable[D.context.background]
        (fun x : Sample k Aux => (x.1.val.2.2.1 j : ℂ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp D.context.phases_readable)
    by_cases hj : j.val = 0
    · simpa [centreValue, hj] using
        ((D.decode_measurable m j i).sub (measurable_const.mul hζ)).div_const (2 : ℂ)
    · simpa [centreValue, hj] using D.decode_measurable m j i
  decode_bounded := by
    intro m x j i
    by_cases hj : j.val = 0
    · simp only [centreValue, hj, ite_true, norm_div]
      have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [htwo, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc
        ‖D.decode m x j i - μ * (x.1.val.2.2.1 j : ℂ)‖ ≤
            ‖D.decode m x j i‖ + ‖μ * (x.1.val.2.2.1 j : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 * 2 := by
          rw [norm_mul, Circle.norm_coe, mul_one]
          linarith [D.decode_bounded m x j i]
    · simpa [centreValue, hj] using D.decode_bounded m x j i

/-- Discrepancy against the centred projected readings, at a site in the common word. -/
def discrepancy (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val) : ℝ :=
  ∑ j : Fin k, ‖word (centrePrediction μ hμ D) x j i -
    projectedReading A μ j (shiftAt A i.val x.1)‖

/-- Expected starred error on the given family of primes. -/
def rowError (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν)
    (V : Finset Nat.Primes) : ℝ :=
  ∫ x, primeMean ℝ V (fun p =>
    rowMean ℝ P J p (A.prefixModel.z x.1) (discrepancy μ hμ D x)) ∂law A P ν

/-- Sum the centred errors at the two scales. -/
def combinedError (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν) : ℝ :=
  rowError μ hμ D (largePrimes P) + rowError μ hμ D (smallPrimes B P)

/-- The expected block moment for the first centred decoded component. -/
def blockMoment (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν) (r : ℕ) : ℝ :=
  OrdinaryV89.AffineLargeBlocksSpec.blockMoment (centrePrediction μ hμ D) (by omega) r

/-- The full interval prediction correlation, retaining the original recovery weight. -/
def fullCorrelation (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)
    (D : VectorPrediction A 1 B P J ν) : ℂ :=
  OrdinaryV89.AffineLargeCorrelationSpec.fullCorrelation
    (correlationData h hh h₀) (centrePrediction μ hμ D)

/-- Simultaneous uncentred prediction hypotheses at a fixed pair of prime scales. -/
def PredictionHypotheses (A : Model k hk) (B : ℕ) (P J : ℕ → ℕ+)
    (D : ∀ n, Prediction A 1 B (P n) (J n)) : Prop :=
  AdmissibleB B ∧
    Tendsto (fun n => (P n).val) atTop atTop ∧
    Tendsto (fun n => (J n).val) atTop atTop ∧
    Tendsto (fun n => OrdinaryV89.AffinePredictionSpec.combinedError (D n).vector) atTop (𝓝 0) ∧
    ∃ M : ℕ → ℕ+,
      (∀ n, ∀ᵐ x ∂law A (P n) (D n).auxiliaryLaw,
        (conditionalMessageSupport (D n).vector.context x).card ≤ (M n).val) ∧
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val))
        atTop (𝓝 0)

def centreValueType := type_of% @centreValue
def originalReadingType := type_of% @originalReading
def projectedReadingType := type_of% @projectedReading
def correlationDataType := type_of% @correlationData
def correlationType := type_of% @correlation
def shortNormMeanType := type_of% @shortNormMean
def centrePredictionType := type_of% @centrePrediction
def discrepancyType := type_of% @discrepancy
def rowErrorType := type_of% @rowError
def combinedErrorType := type_of% @combinedError
def blockMomentType := type_of% @blockMoment
def fullCorrelationType := type_of% @fullCorrelation
def PredictionHypothesesType := type_of% @PredictionHypotheses

end

end ShiftLimits.CentredSpec
