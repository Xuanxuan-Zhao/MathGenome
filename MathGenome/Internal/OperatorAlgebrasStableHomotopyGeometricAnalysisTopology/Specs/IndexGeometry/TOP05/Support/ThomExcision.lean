import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

namespace IndexGeometry.TOP05.ThomExcisionSpec
open BottSpaceSpec ThomFunctorSpec

def excision : Prop :=
  ∀ {B : BU} (M : Realization B), M.Invariance → M.Excision

end IndexGeometry.TOP05.ThomExcisionSpec
