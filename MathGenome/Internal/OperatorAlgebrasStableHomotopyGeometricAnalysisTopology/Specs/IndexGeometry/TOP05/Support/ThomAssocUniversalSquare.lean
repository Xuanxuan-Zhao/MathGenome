import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorRanks

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.Universal
open BottSpaceSpec

def squareSpec : Prop :=
  ∀ (B : BU) (_F : BottSystem B)
    {a b : C(B.Space × B.Space × B.Space, B.Space)}
    (d e : ContinuousMap.Homotopy a b),
    ∃ H : d.toContinuousMap.Homotopy e.toContinuousMap,
      (∀ t x, H (t,0,x) = a x) ∧ (∀ t x, H (t,1,x) = b x)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.Universal
