import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DGateData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorRecords

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ArithmeticShiftLaws.DDivisorRecordSpec

open ComplexShiftLimits.Companion
open AffineRecords
open AffineRecordCodeSpec
open AffineRecordAccessSpec (shiftedResidue)
open CodingModelSpec (Cutoff)
open DGateDataSpecs (balancedValue centreWeightValue cutoffCountValue divisorSetValue
  extraCountValue primePartitionValue primeWindowValue productLengthValue weightCapValue)
open DivisorGatesSpec (intervalMassBoundValue)

noncomputable section

def addressBoundsStatement : Prop := DivisorRecordsSpec.addressBoundsStatement
def recordingFlagsStatement : Prop := DivisorRecordsSpec.recordingFlagsStatement
def decodedReportStatement : Prop := DivisorRecordsSpec.decodedReportStatement
def messageMeasurableStatement : Prop := DivisorRecordsSpec.messageMeasurableStatement
def recordingProbabilityStatement : Prop := DivisorRecordsSpec.recordingProbabilityStatement
def entropyBoundStatement : Prop := DivisorRecordsSpec.entropyBoundStatement

def flagsReadableStatement : Prop := AffineRecordAccessSpec.flagsReadableStatement
def probeStatement : Prop := DivisorRecordsSpec.probeStatement
def approximantReadableStatement : Prop := DivisorRecordsSpec.approximantReadableStatement
def reconstructionStatement : Prop := DivisorRecordsSpec.reconstructionStatement

/-- The coding budget and weighted squared error use the same message and the same
completed prefix at the original time cutoff `B * T₀`. The estimate applies
directly to each conditional mean. -/
def simultaneousBoundsStatement : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 10 →
    ∀ {k r : ℕ} {v : Factors k} {A : DAffineDataSpec.Model v} (O : Observable A)
      (R : ReadingFamily A r) (B : Cutoff) (q₀ : ℕ+) (f : PositiveRecord k → ℝ),
      0 < r → IsApproximant O R B q₀ (η / 20) f →
      ∃ Λ : ℝ, 10 < Λ ∧
      ∀ (lam : ℝ), Λ ≤ lam →
      ∀ (massConstant : ℝ), 0 < massConstant →
      ∀ (parts : ∀ Y : ℝ, primePartitionValue (primeWindowValue lam Y) r
        (extraCountValue lam)), balancedValue lam r parts →
      ∀ (δ : ℝ), 0 < δ → ∀ᶠ Y in atTop, ∀ (T₀ : Cutoff) (F₀ : ℝ),
        intervalMassBoundValue massConstant lam Y T₀.val →
        Covers (primeWindowValue lam Y) q₀ F₀ →
        ∀ᶠ n : ℕ in atTop,
          let P := primeWindowValue lam Y
          let K := productLengthValue Y
          let E := divisorSetValue P K T₀.val
          let b := cutoffCountValue lam
          let M₀ := weightCapValue E K b
          let ρ := centreWeightValue E P b
          let μ := BCodingDataSpecs.completedPrefixValue A.prefixModel.toPrefixData
            (scaledCutoff B T₀)
          0 < n ∧ M₀ * (K₀ R lam Y B T₀ n F₀ + 1) / (n : ℝ) ≤ η ∧
            ∀ i : Fin n,
              let Vᵢ := O.V ∘ DAffineDataSpec.shiftAt A (i.val : ℤ)
              let Yᵢ := conditionalMean O R lam Y B T₀ n F₀ i
              let err := ∫ y, ρ (shiftedResidue A (i.val : ℤ) y) *
                |Vᵢ y - Yᵢ y| ^ 2 ∂μ
              err ≤ η / 10 + (5 / 2 : ℝ) *
                A.prefixModel.toPrefixData.expectation B (fun x => |O.V x - f x| ^ 2) + δ ∧
              err < η

end

end ArithmeticShiftLaws.DDivisorRecordSpec
