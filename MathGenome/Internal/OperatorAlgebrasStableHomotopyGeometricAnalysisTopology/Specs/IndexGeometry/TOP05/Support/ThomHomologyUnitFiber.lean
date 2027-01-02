import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology

namespace IndexGeometry.TOP05.ThomHomologyUnitFiberSpec
open P202Specs.CupProduct ThomHomologySpec

def normalization : Prop :=
  ∀ (A : ThomLevels.Utower) (R : ThomRingSpec.Ring A) (c : RankOneSpec.Coordinate A R)
    (x : H ℤ ComplexProjectiveSpec.limitSpace 2) (b : Tables A),
    Positive x → generators A R c x b → ∃ e g, fiberClass A R c b e g

end IndexGeometry.TOP05.ThomHomologyUnitFiberSpec
