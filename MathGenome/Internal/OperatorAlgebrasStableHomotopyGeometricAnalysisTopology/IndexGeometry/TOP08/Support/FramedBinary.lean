import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTubeData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTubeJoin

namespace IndexGeometry.TOP08.FramedBinary

/-- Join the sheets along a lifted tube, choosing the retained caps after
the tube radius is known. -/
theorem joinTwo : FramedBinarySpec.joinTwoType := by
  intro X A m R _ b P S h l r ι _ o p simple transverse c hc hc' clear
  obtain ⟨ε, hε, ⟨B⟩⟩ :=
    Meridian.existsTube R b P S h l r o simple transverse c hc hc' clear
  exact joinWithTube R b P S h l r o simple transverse c hc hc' clear ε hε B

end IndexGeometry.TOP08.FramedBinary
