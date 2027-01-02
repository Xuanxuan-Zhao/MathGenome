import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RegularNeighborhood

open SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.CutPLSpec
open RegularNeighborhood Structures

def exists_structure : Prop :=
  ∀ {m : ℕ}, 3 ≤ m → ∀ (M : Model m) {c : ℝ}, 0 < c → c < 1 →
    ∃ d : TopologicalManifold m .halfSpace ↥(cut M c), ∃ pl : PLAtlas d.atlas,
      let P : PLManifold :=
        { dim := m, kind := .halfSpace, carrier := ↥(cut M c),
          top := inferInstance, data := d, pl := pl }
      DualCells.bd P = {x : ↥(cut M c) | x.val ∈ level M c} ∧
      ∃ (V : Type) (K : Complex V), K.faces.Finite ∧
        ∃ h : Triangulation K P, PLTriangulation (patches d.atlas) K h

end IndexGeometry.TOP08.CutPLSpec
