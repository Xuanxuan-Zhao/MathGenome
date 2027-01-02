import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

namespace IndexGeometry.TOP05.ThomProductsSpec
open BottSpaceSpec ThomFunctorSpec

def multiplicative : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B), M.Invariance → Multiplicative F M

end IndexGeometry.TOP05.ThomProductsSpec
