import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

namespace IndexGeometry.TOP05.ThomCubeSuspensionSpec
open BottSpaceSpec ThomFunctorSpec

def diskFormula : Prop :=
  ∀ {B : BU} (M : Realization B), M.Invariance → M.DiskFormula

end IndexGeometry.TOP05.ThomCubeSuspensionSpec
