import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Centred
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineSmallRows

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.CentredMarkSpec

open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffinePublicSpec (Prediction)
open OrdinaryV89.AffineSmallRowsSpec (baseDensity blockSlots smallRowMean)
open ShiftLimits.VaryingRecordsSpec (Model)
open ShiftLimits.CentredSpec (centrePrediction)

noncomputable section

section

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}
  {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}

/-- The projected letter enters at the empty vertex. All other vertices
read the centred decoded block, including vertices coinciding with the base. -/
def markedDensity (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val) : ℂ :=
  let bj := (blockSlots P J).symm i
  baseDensity k P (firstBlock (centrePrediction μ hμ D) (by omega) x bj.1) bj.2
    (CentredSpec.projectedReading A μ ⟨0, by omega⟩ (shiftAt A i.val x.1))

/-- Average the marked cube densities on the small-prime rows. -/
def markedMean (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν)
    (x : Sample k Aux) : ℂ :=
  smallRowMean (B := B) (A.prefixModel.z x.1) (markedDensity μ hμ D x)

end

open Classical in
def blockFormulaStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}
    {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν) (x : Sample k Aux),
    markedMean μ hμ D x =
      (1 / (J.val : ℂ)) * ∑ b : Fin J.val,
        primeMean ℂ (smallPrimes B P) (fun r =>
          (r.val : ℂ) / (P.val : ℂ) *
            ∑ j ∈ (Finset.univ : Finset (Fin P.val)).filter (fun j =>
              letI : NeZero r.val := ⟨r.property.ne_zero⟩
              ProfiniteInt.Divides r.val (A.prefixModel.z x.1 +
                ((b.val * P.val + j.val : ℕ) : ProfiniteInt))),
              baseDensity k P (firstBlock (centrePrediction μ hμ D) (by omega) x b) j
                (CentredSpec.projectedReading A μ ⟨0, by omega⟩
                  (shiftAt A ((b.val * P.val + j.val : ℕ) : ℤ) x.1)))

/-- At fixed dyadic separation, the marked cube mean recovers the expected
power of the centred block norm, with an error tending to zero. -/
def centredMarkStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ), ∀ hμ : ‖μ‖ ≤ 1,
    ∀ (B : ℕ) (P J : ℕ → ℕ+) (D : ∀ n, Prediction A 1 B (P n) (J n)),
    CentredSpec.PredictionHypotheses A B P J D →
      Tendsto (fun n =>
        (CentredSpec.blockMoment μ hμ (D n).vector (2 ^ k) : ℂ) -
          ∫ x, markedMean μ hμ (D n).vector x ∂law A (P n) (D n).auxiliaryLaw)
        atTop (𝓝 0)

def markedDensityType := type_of% @markedDensity
def markedMeanType := type_of% @markedMean

end
end ShiftLimits.CentredMarkSpec
