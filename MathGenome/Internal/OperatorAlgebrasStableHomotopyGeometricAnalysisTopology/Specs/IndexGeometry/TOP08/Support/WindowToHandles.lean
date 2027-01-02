import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

namespace IndexGeometry.TOP08.WindowToHandlesSpec
open JointTopology HandleData SurgeryData SideMorse TestSphere

def build : Prop :=
  ∀ {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (K : Collared C), 5 ≤ d → ConnectedSpace L.X → SurgeryData.IsHCobordism C →
    ∀ R : Region.{0} d, IsEmpty R.S.X → R.W = C.W → R.A = L.toBody → R.B = N.toBody →
      HEq R.lo C.incoming.map → HEq R.hi C.outgoing.map →
      HEq R.left K.left → HEq R.right K.right →
      ∀ J : Height R, ∀ W : Window J 2 (d-2),
        W.c = 1 → W.tail = [] → Nonempty (TwoLayer C 2)

end IndexGeometry.TOP08.WindowToHandlesSpec
