import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace IndexGeometry.TOP08.MatrixFaceCWSpec
open JointTopology.HandleData

/-- The two pair comparisons needed for the lifted test in TOP08-3.A1. -/
def statement : Prop :=
  ∀ {d : ℕ} {L N : Closed.{0} d} (C : Cobordism L N), 5 ≤ d → Collared C →
    LiftedTestSpec.cwPairType (Set.range C.incoming.map) ∧
    LiftedTestSpec.cwPairType (Set.range C.outgoing.map)

end IndexGeometry.TOP08.MatrixFaceCWSpec
