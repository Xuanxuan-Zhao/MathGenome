import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialRecord
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInitial

namespace ComplexShiftLimits.Companion.InitialRecord

open OrdinaryV89

/-- Apply the affine initial-code theorem to the observable on the shared
projected-test field. The change of units preserves the observable itself. -/
theorem initialRecord : InitialRecordSpec.initialRecordStatement := by
  intro k v A V hV hfinite hbound
  let O : AffineRecordCodeSpec.Observable A := ⟨V, hV, hfinite, hbound⟩
  refine ⟨(AffineInitial.initialWeightedCode O ⟨1, zero_lt_one⟩).1, ?_⟩
  intro B
  exact (AffineInitial.initialWeightedCode O B).2

end ComplexShiftLimits.Companion.InitialRecord
