import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.IidJoining

namespace ComplexShiftLimits

/-- Disjointness of iid and zero-entropy processes in a stationary joining. -/
theorem iidZeroEntropyJoining : DisjointSpec.iidZeroEntropyJoiningStatement :=
  ShiftLimits.iidZeroEntropyJoining

end ComplexShiftLimits
