import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DDivisorRecord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorRecords

open Filter MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.DDivisorRecord

open ComplexShiftLimits.Companion
open DDivisorRecordSpec

theorem addressBounds : addressBoundsStatement := DivisorRecords.addressBounds

theorem recordingFlags : recordingFlagsStatement := DivisorRecords.recordingFlags

theorem decodedReport : decodedReportStatement := DivisorRecords.decodedReport

theorem messageMeasurable : messageMeasurableStatement := DivisorRecords.messageMeasurable

theorem recordingProbability : recordingProbabilityStatement := DivisorRecords.recordingProbability

theorem entropyBound : entropyBoundStatement := DivisorRecords.entropyBound

theorem flagsReadable : flagsReadableStatement := AffineRecordAccess.flags_readable

theorem probe : probeStatement := DivisorRecords.probe

theorem approximantReadable : approximantReadableStatement :=
  DivisorRecords.approximantReadable

theorem reconstruction : reconstructionStatement := DivisorRecords.reconstruction

theorem simultaneousBounds : simultaneousBoundsStatement := by
  intro η hη hηsmall k r v A O R B q₀ f hr hf
  obtain ⟨Λ, hΛ, bounds⟩ := DivisorRecords.simultaneousBounds η hη hηsmall O R B q₀ f hr hf
  refine ⟨Λ, hΛ, ?_⟩
  intro lam hlam massConstant hmass parts hparts δ hδ
  filter_upwards [bounds lam hlam massConstant hmass parts hparts δ hδ] with Y hY
  intro T₀ F₀ hmassY hcover
  filter_upwards [hY T₀ F₀ hmassY hcover] with n hn
  refine ⟨hn.1, hn.2.1, ?_⟩
  intro i
  have hmean := (reconstruction O R lam Y B T₀ n F₀).2.2
  have herror : (fun y => |(O.V ∘ DAffineDataSpec.shiftAt A (i.val : ℤ)) y -
      AffineRecordCodeSpec.conditionalMean O R lam Y B T₀ n F₀ i y| ^ 2) =ᵐ[
        BCodingDataSpecs.completedPrefixValue A.prefixModel.toPrefixData
          (AffineRecordCodeSpec.scaledCutoff B T₀)]
      AffineRecordErrorSpec.squareLoss O R lam Y B T₀ n F₀ i := by
    filter_upwards [hmean] with y hy
    simp only [AffineRecordErrorSpec.squareLoss, Function.comp_apply, hy i]
  have hb := hn.2.2 i
  dsimp only at hb ⊢
  rw [integral_congr_ae (herror.mono fun _ h => congrArg (_ * ·) h)]
  exact hb

end ArithmeticShiftLaws.DDivisorRecord
