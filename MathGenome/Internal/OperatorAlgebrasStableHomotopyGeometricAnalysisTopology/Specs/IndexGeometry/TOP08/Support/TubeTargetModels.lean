import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTargetLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTargetAlgebra

namespace IndexGeometry.TOP08.TubeTarget.Models
open JointTopology.Homotopy P202.Cellular P202Specs.Topology DeckSpec
open P202.Topology.MappingCylinder SimpleMaps SmoothPDSpec

def statement : Prop :=
  TubeSpec.extensionTorsion →
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Finite (Σ n, Cell X n)] (m : ℕ) [CWStructure (Fin m)] (x : X),
    let f : C(Fin m,X) := ContinuousMap.const _ x
    x ∈ skeleton X 0 →
    (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) →
    (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ j, openCell (Fin m) 0 (b j) = {j}) →
    ∀ hf : IsCellular f, letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (P202.Topology.MappingCylinder.Space f) n) →
    ∀ c, ∃ l : Lifts.Data (top f) (retract f) c,
      ∀ (A : Subcomplex X) (T : Subcomplex (P202.Topology.MappingCylinder.Space f)),
        T.carrier = top f '' A.carrier →
        ∀ (C : Chains (Pi1 X (retract f c))) (P : Model A (retract f c) C),
          Nonempty (Cap.Enlargement l.j l.φ P T)

end IndexGeometry.TOP08.TubeTarget.Models
