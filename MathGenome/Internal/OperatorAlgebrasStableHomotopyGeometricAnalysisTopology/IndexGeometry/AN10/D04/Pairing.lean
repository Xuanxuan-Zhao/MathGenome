import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Pairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.OddPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.EvenPair

namespace IndexGeometry.AN10.D04.Pairing
universe u v

/-- Odd and even Fredholm index pairings for the norm closure of a
represented spectral triple algebra, with the unital K-group identifications. -/
theorem pairing : Spec.pairing.{u,v} :=
  ⟨OddPair.pairing, EvenPair.pairing, StableOperations.unitaryGroup⟩

end IndexGeometry.AN10.D04.Pairing
