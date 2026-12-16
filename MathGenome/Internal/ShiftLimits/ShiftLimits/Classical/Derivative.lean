import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Derivative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Derivative

namespace ShiftLimits.Classical

/-- A uniform power saving for exponential sums on subintervals under a monotone
higher derivative condition. -/
theorem derivativeEstimate : Specs.ShiftLimits.Classical.DerivativeEstimate :=
  OrdinaryV89.Derivative.derivativeEstimate

end ShiftLimits.Classical
