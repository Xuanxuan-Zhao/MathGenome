import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeBlocks
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineSmallRows

namespace ComplexShiftLimits.Companion.TwoScaleDataSpec

open Filter MeasureTheory
open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open scoped BigOperators Topology

noncomputable section

abbrev AdmissibleB := OrdinaryV89.AffinePredictionSpec.AdmissibleB
abbrev largePrimes := OrdinaryV89.AffinePredictionSpec.largePrimes
abbrev smallPrimes := OrdinaryV89.AffinePredictionSpec.smallPrimes
abbrev cutoff := OrdinaryV89.AffinePredictionSpec.cutoff
abbrev Sample := OrdinaryV89.AffinePredictionSpec.Sample
abbrev law := @OrdinaryV89.AffinePredictionSpec.law
abbrev PredictionContext := @OrdinaryV89.AffinePredictionSpec.PredictionContext
abbrev VectorPrediction := @OrdinaryV89.AffinePredictionSpec.VectorPrediction
abbrev conditionalMessageSupport := @OrdinaryV89.AffinePredictionSpec.conditionalMessageSupport
abbrev rowMean := @OrdinaryV89.AffinePredictionSpec.rowMean
abbrev intervalMean := @OrdinaryV89.AffinePredictionSpec.intervalMean
abbrev primeMean := @OrdinaryV89.AffinePredictionSpec.primeMean
abbrev word := @OrdinaryV89.AffinePredictionSpec.word
abbrev zeroExtendWord := @OrdinaryV89.AffinePredictionSpec.zeroExtendWord
abbrev blockIndex := OrdinaryV89.AffinePredictionSpec.blockIndex
abbrev firstBlock := @OrdinaryV89.AffinePredictionSpec.firstBlock
abbrev recoveryWeight := @OrdinaryV89.AffineRecoverSpec.recoveryWeight
abbrev predictedArray := @OrdinaryV89.AffineLargeCorrelationSpec.predictedArray
abbrev fullCorrelation := @OrdinaryV89.AffineLargeCorrelationSpec.fullCorrelation
abbrev blockMoment := @OrdinaryV89.AffineLargeBlocksSpec.blockMoment
abbrev cubeArrays := @OrdinaryV89.AffineSmallRowsSpec.cubeArrays

variable {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}
  {Aux : Type} [MeasurableSpace Aux] {P J : ℕ+} {ν : Measure Aux}

/-- The sum over components of the errors at one site of the common word. -/
def discrepancy (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val) : ℝ :=
  ∑ j : Fin k, ‖word D x j i -
    ArrayProjectionSpec.shiftedProjectedReading e A j (i.val : ℤ) x.1‖

/-- The sum of the two prime-family row errors under the same product law. -/
def combinedError (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν) : ℝ :=
  (∫ x, primeMean ℝ (largePrimes P) (fun q =>
    rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy e D x)) ∂law A P ν) +
  (∫ x, primeMean ℝ (smallPrimes B P) (fun r =>
    rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy e D x)) ∂law A P ν)

/-- The normalized log of a uniform bound on conditional message support. -/
def messageRate (P M : ℕ+) : ℝ :=
  Real.log (M.val : ℝ) / ((P.val : ℝ) / Real.log (P.val : ℝ))

/-- The cube density in which only the empty vertex reads the decoded projection. -/
def replacedDensity (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) (i : Fin (P * J).val) : ℂ :=
  let bj := (OrdinaryV89.AffineSmallRowsSpec.blockSlots P J).symm i
  OrdinaryV89.AffineSmallRowsSpec.baseDensity k P (firstBlock D hk x bj.1) bj.2
    (ArrayProjectionSpec.shiftedProjectedReading e A ⟨0, hk⟩ (i.val : ℤ) x.1)

/-- The expectation of the block mean of the normalized order-`k` cube powers. -/
def cubeMoment (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) : ℝ :=
  blockMoment D hk (2 ^ k)

/-- Success at fixed scale separation and period. Each vector prediction carries
the readable background, its joint conditional phase law, and a common decoder.
The bound `M n` counts conditionally possible messages almost surely. -/
def Successful (e : K ≃ᵐ Circle) {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
    {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
    (D : ∀ n, VectorPrediction A d₀ B (P n) (J n) (ν n)) (M : ℕ → ℕ+) : Prop :=
  AdmissibleB B ∧
  Tendsto (fun n => (P n).val) atTop atTop ∧
  Tendsto (fun n => (J n).val) atTop atTop ∧
  (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
    (conditionalMessageSupport (D n).context x).card ≤ (M n).val) ∧
  Tendsto (fun n => messageRate (P n) (M n)) atTop (𝓝 0) ∧
  Tendsto (fun n => combinedError e (D n)) atTop (𝓝 0)

abbrev AdmissibleBType := type_of% @AdmissibleB
abbrev largePrimesType := type_of% @largePrimes
abbrev smallPrimesType := type_of% @smallPrimes
abbrev cutoffType := type_of% @cutoff
abbrev SampleType := type_of% @Sample
abbrev lawType := type_of% @law
abbrev PredictionContextType := type_of% @PredictionContext
abbrev VectorPredictionType := type_of% @VectorPrediction
abbrev conditionalMessageSupportType := type_of% @conditionalMessageSupport
abbrev rowMeanType := type_of% @rowMean
abbrev intervalMeanType := type_of% @intervalMean
abbrev primeMeanType := type_of% @primeMean
abbrev wordType := type_of% @word
abbrev zeroExtendWordType := type_of% @zeroExtendWord
abbrev blockIndexType := type_of% @blockIndex
abbrev firstBlockType := type_of% @firstBlock
abbrev recoveryWeightType := type_of% @recoveryWeight
abbrev predictedArrayType := type_of% @predictedArray
abbrev fullCorrelationType := type_of% @fullCorrelation
abbrev blockMomentType := type_of% @blockMoment
abbrev cubeArraysType := type_of% @cubeArrays
abbrev discrepancyType := type_of% @discrepancy
abbrev combinedErrorType := type_of% @combinedError
abbrev messageRateType := type_of% @messageRate
abbrev replacedDensityType := type_of% @replacedDensity
abbrev cubeMomentType := type_of% @cubeMoment
abbrev SuccessfulType := type_of% @Successful

end

end ComplexShiftLimits.Companion.TwoScaleDataSpec
