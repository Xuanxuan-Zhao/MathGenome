import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTraceMesh
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceCollars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceBases
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTracePaths

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

/-- Triangulate each trace, using the same aligned collars for its marked
base triangulations and the local path estimates on their product union. -/
theorem traceMeshes {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
    (da : Describes (tests A) A) (D : Schedule A L U S c) (smooth : SmoothSchedule D) :
    ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh A S (D.trace i) P := by
  apply traceMeshesFromProducts da D smooth
  intro W plots depth i pos C low high
  obtain ⟨J⟩ := alignedTraceCollars da D smooth W plots depth i pos C low high
  exact ⟨J, markedTraceBases da D smooth W plots depth i pos C low high J,
    localTracePaths da D smooth W plots depth i pos C low high J⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
