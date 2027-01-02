import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_8

namespace IndexGeometry.TOP08.Puncture
open Geometry Set

def cellularStatement : Prop :=
  ∀ (B : IncomingManifold) (C : MarkedCobordism B),
    LiftedTestSpec.cwPairType (range C.incoming.incl) ∧
    LiftedTestSpec.cwPairType (range C.outgoing.incl)

end IndexGeometry.TOP08.Puncture
