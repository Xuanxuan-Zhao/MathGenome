import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RegularNeighborhood
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine

namespace IndexGeometry.TOP08.CutTriangulationSpec
open RegularNeighborhood Structures

def exists_graph : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (M : Model m) (c : ℝ), 0 < c → c < 1 →
    ∃ (V : Type) (_ : Fintype V) (K : Complex V), K.faces.Finite ∧
      ∃ h : Triangulation K ↥(cut M c),
        Refinement.Poly (Set.range (fun x : ↥(realization K) => (x.val, (h x).val)))

end IndexGeometry.TOP08.CutTriangulationSpec
