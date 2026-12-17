import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.FiniteReadings
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Readings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReadingField

namespace ComplexShiftLimits.Companion.FiniteReadings

/-- The indexed form of the affine approximation on the projected test field. -/
theorem finiteReadings : FiniteReadingsSpec.finiteReadingsStatement :=
  ShiftLimits.Coding.Readings.finiteReadings

theorem orbitReadingOnStratum : FiniteReadingsSpec.orbitReadingOnStratumStatement :=
  OrdinaryV89.AffineReadingField.orbitReading_on_stratum

end ComplexShiftLimits.Companion.FiniteReadings
