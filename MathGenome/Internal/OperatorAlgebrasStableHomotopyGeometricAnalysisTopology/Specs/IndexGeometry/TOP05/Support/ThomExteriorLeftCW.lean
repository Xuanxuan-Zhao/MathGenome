import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cellular

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec P202.Cellular JointTopology.Homotopy

/-- Cellularity for some CW structure on the domain and the fixed tower on BU. -/
def LeftCellular {B : BU} (P : Base B) : Prop :=
  ∃ cw : CWStructure P.X,
    letI := cw
    letI := B.tower.cw
    ∀ n : ℕ, Set.MapsTo P.f (skeleton P.X (n : ℤ)) (skeleton B.Space (n : ℤ))

def leftCWReplacementSpec : Prop :=
  ∀ {B : BU} (P : Base B), PathConnectedSpace P.X →
    ∃ Q R D : Base B, PathConnectedSpace Q.X ∧ LeftCellular Q ∧
      ∃ (a : Over Q R) (b : Over D R) (c : Over D P),
        HPi.Spec.weakEquivalence a.g ∧ HPi.Spec.weakEquivalence b.g ∧
          HPi.Spec.weakEquivalence c.g

end IndexGeometry.TOP05.ThomFunctor.Exterior
