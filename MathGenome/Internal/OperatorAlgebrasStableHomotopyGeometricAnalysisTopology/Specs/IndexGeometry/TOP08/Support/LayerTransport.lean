import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerFramedBands

namespace IndexGeometry.TOP08.LayerTransport
open SideMorse TestSphere LayerFramedBands LayerPosition Set

def transportType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 →
    ConnectedEnds R → IncomingIso R → ∀ F ∈ W.faces,
    ∀ (S : Spanning W F) (I : Isotopy J W.b), Supported I (Axes W) →
    ∀ T, Act I S.early T → Marked J W.b T → Cross F T →
    (∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis T))) →
    ∃ Z : Window J q (r+1), Thinned W Z ∧ Z.lower = W.lower ∧
      ∃ A : Test Z F, axis A.early = axis T

end IndexGeometry.TOP08.LayerTransport
