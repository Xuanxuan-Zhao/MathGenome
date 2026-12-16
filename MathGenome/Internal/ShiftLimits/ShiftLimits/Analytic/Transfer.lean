import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Transfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Transfer

namespace ShiftLimits.Analytic.Transfer

/-- Long twisted-sum cancellation transfers to local cancellation for the
fixed nilmanifold test under exact small-prime dilations. -/
theorem transfer.{u, v} : TransferSpec.transferStatement.{u, v} :=
  OrdinaryV89.Transfer.transfer.{u, v}

end ShiftLimits.Analytic.Transfer
