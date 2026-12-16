import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.PhaseAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

namespace ShiftLimits.Coding

/-- Phase averaging over the two prime families of the simultaneous prediction. -/
theorem phaseAverage : PhaseAverageSpec.phaseAverageStatement :=
  OrdinaryV89.AffinePhaseAverage.phaseAverage

end ShiftLimits.Coding
