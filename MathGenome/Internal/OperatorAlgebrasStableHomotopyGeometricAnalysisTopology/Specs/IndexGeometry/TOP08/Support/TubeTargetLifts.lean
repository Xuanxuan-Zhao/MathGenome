import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTarget

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget.Lifts
open JointTopology.Homotopy P202.Cellular P202Specs.Topology DeckSpec
open P202.Topology.MappingCylinder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Data (i : C(X,Y)) (r : C(Y,X)) (c : Y) where
  φ : Pi1 X (r c) ≃* Pi1 Y c
  inverse : φ.symm.toMonoidHom = inducedAt r c
  j : C(IdSpace (r c), IdSpace c)
  s : C(IdSpace c, IdSpace (r c))
  proj_j : ∀ z, projection (.id Y) c (j z) = i (projection (.id X) (r c) z)
  proj_s : ∀ z, projection (.id X) (r c) (s z) = r (projection (.id Y) c z)
  j_move : ∀ g z, j (move g z) = move (φ g) (j z)
  s_move : ∀ g z, s (move g z) = move (φ.symm g) (s z)
  sj : ∀ z, s (j z) = z
  js : ∀ y, projection (.id Y) c y ∈ Set.range i → j (s y) = y

def statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Finite (Σ n, Cell X n)] (m : ℕ) [CWStructure (Fin m)] (x : X),
    let f : C(Fin m,X) := ContinuousMap.const _ x
    x ∈ skeleton X 0 →
    (∀ n, 0 < n → IsEmpty (Cell (Fin m) n)) →
    (∃ b : Fin m ≃ Cell (Fin m) 0, ∀ j, openCell (Fin m) 0 (b j) = {j}) →
    ∀ hf : IsCellular f, letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (P202.Topology.MappingCylinder.Space f) n) →
    ∀ c, Nonempty (Data (top f) (retract f) c)

end IndexGeometry.TOP08.TubeTarget.Lifts
