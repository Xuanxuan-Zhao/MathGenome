import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1

namespace IndexGeometry.TOP08.SmoothBoundaryOrientationSpec

def smooth : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
      DualCells.fundamental (M.model.boundary M) z.val →
        PDSpec.boundaryOrientation.{0,0} (X := TopCat.of M) P.sub.carrier M.dim (PDSpec.cls z)

end IndexGeometry.TOP08.SmoothBoundaryOrientationSpec
