import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth

namespace IndexGeometry.TOP08.OddNullCollarsSpec
open Geometry

def existence : Prop :=
  ∀ {P M : Space} (j : BoundaryMarking P M), Nonempty (CollarChart j)

end IndexGeometry.TOP08.OddNullCollarsSpec
