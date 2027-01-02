import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LaurentApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CompanionLoop

namespace Specs.IndexGeometry.AN10.D01
universe u

/-- AN-10, Lemma 7.11. The two approximation clauses only need completeness.
The last clause gives the normalized companion and a continuous family
of based homotopies for each degree bound. -/
def linearize : Prop :=
  LaurentApprox.approximateLoop.{u} ∧
  LaurentApprox.approximateHomotopy.{u} ∧
  CompanionLoop.linearization.{u}

end Specs.IndexGeometry.AN10.D01
