import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualMiddle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleCollars

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMiddleSmoothing
namespace IndexGeometry.TOP08.HandleBlockGeometry

/-- The charts are chosen for the whole level. The block construction then
chooses an enlargement avoiding each prescribed family of cylinder lines. -/
theorem Sided.reflect_middle_conditional (sweeps : Sided.middle_rounded_sweepsSpec) :
    Sided.reflect_middleSpec := by
  intro X _ _ d W L U S c p hp i hi hc hq
  have : T2Space X := W.hausdorff
  obtain ⟨C, build⟩ := sweeps p hp i hi hc hq
  exact Trace.Middle.reflected_of_rounded_sweeps C build

end IndexGeometry.TOP08.HandleBlockGeometry

theorem _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reflect_middle» : _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reflect_middleSpec» :=
  @_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reflect_middle_conditional» (@_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«middle_rounded_sweeps»)
