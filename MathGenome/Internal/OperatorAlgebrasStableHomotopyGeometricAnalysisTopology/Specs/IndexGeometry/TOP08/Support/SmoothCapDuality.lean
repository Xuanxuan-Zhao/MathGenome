import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1

namespace IndexGeometry.TOP08.SmoothCapDualitySpec
open DualCells

def smooth : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
      fundamental (M.model.boundary M) z.val →
      ∀ L : LocalSpec.System.{0,0} M,
        duality L P.sub.carrier ∅ z.val ∧ duality L ∅ P.sub.carrier z.val

end IndexGeometry.TOP08.SmoothCapDualitySpec
