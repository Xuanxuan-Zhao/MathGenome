import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualSchedule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualMiddle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualCaps

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualMiddle
namespace IndexGeometry.TOP08.HandleBlockGeometry

/-- Reverse a marked schedule given the local reversal for handles with both
disk dimensions positive. The reduction handles births and vacant levels. -/
theorem dualSchedule_conditional (middle : Sided.reflect_middleSpec) : dualScheduleSpec := by
  intro X _ _ d W L U S c p hp
  apply p.reflect_positive hp
  intro i hi hm
  rcases Nat.eq_zero_or_pos (d + 1 - i.val) with hq | hq
  · exact p.reflect_caps hp i hi hm hq
  · exact middle p hp i hi hm hq

end IndexGeometry.TOP08.HandleBlockGeometry

theorem _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«dualSchedule» : _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«dualScheduleSpec» :=
  @_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«dualSchedule_conditional» (@_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reflect_middle»)
