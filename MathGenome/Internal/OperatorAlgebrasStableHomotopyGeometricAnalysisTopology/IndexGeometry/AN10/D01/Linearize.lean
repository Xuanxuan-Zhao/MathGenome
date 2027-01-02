import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LaurentApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CompanionLoop

namespace IndexGeometry.AN10.D01
universe u

theorem linearize : Specs.IndexGeometry.AN10.D01.linearize.{u} :=
  ⟨LaurentApprox.approximateLoop, LaurentApprox.approximateHomotopy,
    CompanionLoop.linearization⟩

end IndexGeometry.AN10.D01
