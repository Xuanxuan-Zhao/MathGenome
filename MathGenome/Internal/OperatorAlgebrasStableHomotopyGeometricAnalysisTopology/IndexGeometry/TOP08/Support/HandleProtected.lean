import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleProtected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceMesh
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleRelativeSlabs

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Gluing JointTopology.HandleData Set Structures SmoothManifolds.CornerData

/-- Choose the trace meshes first. Interpolate the regular slabs against
those same meshes so that the comparisons on every shared cut agree. -/
theorem assemble_schedule {X : Type} [TopologicalSpace X] {d : ℕ}
    {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
    (charts : Describes (tests A) A) (D : Schedule A L U S c) (smooth : SmoothSchedule D) :
    Nonempty (AssemblyData D) := by
  obtain ⟨compact, _, ⟨W, _, _⟩, _⟩ := smooth.1
  letI : T2Space X := W.hausdorff
  choose T traces using traceMeshes charts D smooth
  obtain ⟨B, R, initial, strips, first, next, top⟩ := relativeSlabs charts D smooth T traces
  exact assemble_cuts D initial traces strips first next top

theorem closed {d} {M N : Closed.{0} d} {C : Cobordism M N} {c}
    (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c) (smooth : SmoothSchedule D) :
    Nonempty (AssemblyData D) :=
  assemble_schedule (closed_charts C.W) D smooth

theorem sided {X : Type} [TopologicalSpace X] [CompactSpace X] {d}
    {W : CornerManifold (d+1) X} {L U S c} (p : Sided W L U S c) (smooth : SmoothSided p) :
    Nonempty (AssemblyData p.toSchedule) :=
  assemble_schedule (describes_corner W) p.toSchedule smooth.1

end IndexGeometry.TOP08.HandleBlockGeometry.Protected
