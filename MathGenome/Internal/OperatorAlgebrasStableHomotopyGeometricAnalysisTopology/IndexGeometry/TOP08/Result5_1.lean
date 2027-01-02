import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Smooth

namespace IndexGeometry.TOP08

abbrev StandardSphere (n : ℕ) : Type := Geometry.StandardSphere n

abbrev IsHomotopySphere (n : ℕ) (M : Space) : Prop :=
  Geometry.IsHomotopySphere n M

abbrev IsExoticSphere (n : ℕ) (M : Space) : Prop :=
  Geometry.IsExoticSphere n M

end IndexGeometry.TOP08
