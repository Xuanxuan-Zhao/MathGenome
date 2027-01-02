import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSchedule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleLocalRounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleJoinedCylinder

namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel

/-- Join two levels along their given cut, retaining the ordered markings
and the prescribed support on the incoming manifold. -/
theorem join : joinSpec := by
  intro d k q A M B L R C r s f g cut l h apart hl hr W E O op big
  obtain ⟨F⟩ := Labels.outerFaces (.join cut l h apart) E.e
  obtain ⟨U, V, D, G, T, P, u, region, base, feet, free, lines, room, earlier, later⟩ :=
    joinedCylinder cut l h apart hl hr E op big F
  obtain ⟨H, tubes⟩ := LocalRounding.rounded P
  rw [← tubes] at room
  obtain ⟨J⟩ := assemble D G F T H region u base feet free lines room earlier later
  exact ⟨J.T, J.low, J.high, J.region, J.H, J.support, J.marked⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
