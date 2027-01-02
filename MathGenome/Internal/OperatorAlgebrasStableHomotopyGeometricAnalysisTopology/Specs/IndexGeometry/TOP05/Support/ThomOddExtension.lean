import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomTowerSpec

def oddExtensionSpec : Prop :=
  ∀ (B : BU) (_F : BottSystem B) (n : ℕ)
    (f : C({x : Disk (2*n+2) // rim x}, B.Space)),
    ∃ g : C(Disk (2*n+2), B.Space), ∀ x : {x : Disk (2*n+2) // rim x}, g x.val = f x

end IndexGeometry.TOP05.ThomFunctor.Exterior
