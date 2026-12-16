import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.LargeRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks

namespace ShiftLimits.Coding.LargeRows

open OrdinaryV89
open LargeRowsSpec

noncomputable section

abbrev recoveryWeight : recoveryWeightType := @AffineRecoverSpec.recoveryWeight

theorem recoveryWeight_periodOne : periodOneStatement := by
  intro k v A d hd q i y
  let _ : NeZero d.period.val := ⟨d.period.property.ne'⟩
  have representative (r : ZMod d.period.val) :
      AffineRecords.positiveRepresentative d.period r = 1 := by
    have h := ZMod.val_lt r
    simp [AffineRecords.positiveRepresentative, show r.val = 0 by omega, hd]
  simp only [recoveryWeightValue, representative]

theorem backgroundMeasurable : backgroundMeasurableStatement :=
  AffineRecover.background_measurable

theorem recoverCorrelation : recoverCorrelationStatement :=
  AffineRecover.recover_correlation

theorem lowerCorrelation : lowerCorrelationStatement :=
  AffineLargeCorrelation.lowerCorrelation

theorem largeBlocks : largeBlocksStatement :=
  AffineLargeBlocks.largeBlocks

end

end ShiftLimits.Coding.LargeRows
