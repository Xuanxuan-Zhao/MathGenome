import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DPhaseAverage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TwoScaleAverage

namespace ArithmeticShiftLaws.DPhaseAverage

/-- Phase averaging with the actual message substituted after controlling the
arrays for the conditionally possible messages. -/
theorem phaseAverage : DPhaseAverageSpec.phaseAverageStatement :=
  ComplexShiftLimits.Companion.TwoScaleAverage.phaseAverage

end ArithmeticShiftLaws.DPhaseAverage
