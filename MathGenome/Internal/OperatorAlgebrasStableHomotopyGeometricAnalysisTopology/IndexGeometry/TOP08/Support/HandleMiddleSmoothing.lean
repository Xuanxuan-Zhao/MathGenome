import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseSweep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePlaneExtension

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseSweep
namespace IndexGeometry.TOP08.HandleBlockGeometry

/-- Choose the forward charts once for the whole level. For each allowed enlargement,
normalize the rim of every handle inside its own enlarged block. -/
theorem Sided.middle_rounded_sweeps_conditional
    (reverseSweep : Sided.reverse_sweep_of_normalizedSpec) :
    Sided.middle_rounded_sweepsSpec := by
  intro X _ _ d W L U S c p hp i hi hc hq
  let : T2Space X := W.hausdorff
  obtain ⟨C⟩ := hp.1.2.1 i
  refine ⟨C, ?_⟩
  intro E sub
  exact reverseSweep p hp i hi hc hq C E sub
    (fun j => Trace.Middle.Original.plane_extension C E j hi hq)

end IndexGeometry.TOP08.HandleBlockGeometry

theorem _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«middle_rounded_sweeps» : _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«middle_rounded_sweepsSpec» :=
  @_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«middle_rounded_sweeps_conditional» (@_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reverse_sweep_of_normalized»)
