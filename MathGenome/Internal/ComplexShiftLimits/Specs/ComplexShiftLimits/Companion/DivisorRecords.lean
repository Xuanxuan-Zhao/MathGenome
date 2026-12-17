import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCost
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordError

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.DivisorRecordsSpec

open AffineRecords AffineModelSpec AffineRecordCodeSpec AffineRecordAccessSpec
  AffineRecordErrorSpec AffineCentreSpec AffineGroupsSpec CodingModelSpec CodingSeedSpec

noncomputable section

def addressBoundsStatement : Prop := memRowPositionsStatement
def recordingFlagsStatement : Prop := recordsAtPriorStatement

/-- The single message recovers the addressed reading exactly on its recording event.
A successor symbol records a letter, and zero denotes an absent letter. -/
def decodedReportStatement : Prop := by
  classical
  exact ∀ {k r : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A r)
    (lam Y : ℝ) (T : Cutoff) (n : ℕ) (y : PositiveRecord k) (d : Address R T n),
    (reportEquiv R T n).symm (message R lam Y T n y) d =
      if RecordsAt R lam Y d.1 d.2.val y then (readAt R d.1 d.2.val y).succ else 0

def messageMeasurableStatement : Prop := AffineRecordCodeSpec.messageMeasurableStatement
def recordingProbabilityStatement : Prop := AffineRecordCostSpec.recordingProbabilityStatement
def entropyBoundStatement : Prop := AffineRecordCostSpec.entropyBoundStatement

def probeStatement : Prop := AffineRecordAccessSpec.probeStatement
def approximantReadableStatement : Prop := AffineRecordAccessSpec.approximantReadableStatement
def reconstructionStatement : Prop := AffineRecordCodeSpec.reconstructionStatement

def weightedLossStatement : Prop := AffineRecordErrorSpec.weightedLossStatement
def uniformLossStatement : Prop := AffineRecordErrorSpec.uniformLossStatement

/-- The entropy budget and the uniform error bound hold for the same finite code
and reconstruction word. The unit prefix for the fixed approximant is the old
prefix at `B`. The tolerance `δ` bounds the uniform remainder as `Y` tends to infinity. -/
def simultaneousBoundsStatement : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 10 →
    ∀ {k r : ℕ} {v : Factors k} {A : Model v} (O : Observable A)
      (R : ReadingFamily A r) (B : Cutoff) (q : ℕ+) (f : PositiveRecord k → ℝ),
      0 < r → IsApproximant O R B q (η / 20) f →
      ∃ Λ : ℝ, 10 < Λ ∧
      ∀ (lam : ℝ), Λ ≤ lam → ∀ (massConstant : ℝ), 0 < massConstant →
      ∀ (parts : ∀ Y : ℝ, PrimePartition (primeWindow lam Y) r (extraCount lam)),
        (∀ j, Tendsto (fun Y => reciprocalSum ((parts Y).groups j)) atTop (𝓝 (beta lam r))) →
        ∀ (δ : ℝ), 0 < δ → ∀ᶠ Y in atTop, ∀ (T : Cutoff) (F : ℝ),
          AffineGatesSpec.intervalMassBound massConstant lam Y T.val →
          Covers (primeWindow lam Y) q F →
          ∀ᶠ n : ℕ in atTop,
            let P := primeWindow lam Y
            let K := productLength Y
            let E := divisorSet P K T.val
            let b := cutoffCount lam
            let M₀ := weightCap E K b
            let ρ := centreWeight E P b
            let μ := completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T)
            0 < n ∧ M₀ * (K₀ R lam Y B T n F + 1) / (n : ℝ) ≤ η ∧
              ∀ i : Fin n,
                let err := ∫ y, ρ (shiftedResidue A (i.val : ℤ) y) *
                  squareLoss O R lam Y B T n F i y ∂μ
                err ≤ η / 10 + (5 / 2 : ℝ) *
                  A.prefixModel.toPrefixData.expectation B (fun x => |O.V x - f x| ^ 2) + δ ∧
                err < η

end
end ComplexShiftLimits.Companion.DivisorRecordsSpec
