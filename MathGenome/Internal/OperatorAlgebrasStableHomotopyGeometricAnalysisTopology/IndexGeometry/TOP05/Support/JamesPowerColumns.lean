import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerColumns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnDegrees
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnCoefficients

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns

/-- The integral column incidences give the signed merge comparison on each
positive weight `p*i` of the circle-labelled configuration space. -/
theorem result : JamesPowerColumnsSpec.result := by
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi
  have incidence := Cells.Sequence.stableIncidence (p*i) (Nat.mul_pos hp.out.pos hi)
  exact Cells.Sequence.comparison_of_stableIncidence p P hF S π u m a
    nat prod dual pres i hi incidence

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns
