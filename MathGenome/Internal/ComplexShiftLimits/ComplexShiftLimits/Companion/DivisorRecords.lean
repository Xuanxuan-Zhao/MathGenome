import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordError

open Filter OrdinaryV89

namespace ComplexShiftLimits.Companion.DivisorRecords

open DivisorRecordsSpec

theorem addressBounds : addressBoundsStatement := AffineRecordCode.mem_rowPositions

theorem recordingFlags : recordingFlagsStatement := AffineRecordCode.recordsAt_prior

theorem decodedReport : decodedReportStatement := by
  intro k r v A R lam Y T n y d
  rw [AffineRecordCodeSpec.message, Equiv.symm_apply_apply]
  rfl

theorem messageMeasurable : messageMeasurableStatement := AffineRecordCode.measurable_message

theorem recordingProbability : recordingProbabilityStatement := AffineRecordCost.recordingProbability

theorem entropyBound : entropyBoundStatement := AffineRecordCost.entropyBound

theorem probe : probeStatement := AffineRecordAccess.probe

theorem approximantReadable : approximantReadableStatement := AffineRecordAccess.approximant_readable

theorem reconstruction : reconstructionStatement := AffineRecordCode.reconstruction_properties

theorem weightedLoss : weightedLossStatement := AffineRecordError.weightedLoss

theorem uniformLoss : uniformLossStatement := AffineRecordError.uniformLoss

theorem simultaneousBounds : simultaneousBoundsStatement := by
  intro η hη hηsmall k r v A O R B q f hr hf
  obtain ⟨Λloss, hΛloss, loss⟩ := uniformLoss η hη hηsmall
  obtain ⟨Λcost, _, cost⟩ := AffineRecordCost.eventualEntropy R B q η hη hηsmall
  refine ⟨max Λloss Λcost, hΛloss.trans_le (le_max_left _ _), ?_⟩
  intro lam hlam massConstant hmass parts hparts δ hδ
  have hloss := loss O R B q f hr hf lam ((le_max_left _ _).trans hlam)
    massConstant hmass parts hparts δ hδ
  have hcost := cost lam ((le_max_right _ _).trans hlam) massConstant hmass
  filter_upwards [hloss, hcost] with Y hLossY hCostY
  intro T F hmassY hcover
  filter_upwards [hCostY T hmassY F hcover] with n hn
  exact ⟨hn.1, hn.2, hLossY T F hmassY hcover n⟩

end ComplexShiftLimits.Companion.DivisorRecords
