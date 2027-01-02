import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMeshGluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set

def traceMeshesSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests A) A → ∀ D : Schedule A L U S c, SmoothSchedule D →
      ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh A S (D.trace i) P

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
