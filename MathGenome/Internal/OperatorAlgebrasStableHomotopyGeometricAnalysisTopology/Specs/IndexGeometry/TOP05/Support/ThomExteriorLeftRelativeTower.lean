import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftCW

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.CellularFiltration
open BottSpaceSpec P202.Cellular

def compactSkeletonSupportSpec : Prop :=
  ∀ (B : BU) (n : ℕ), letI := B.tower.cw
    ∃ K : Set B.Space, IsCompact K ∧ skeleton B.Space (n : ℤ) ⊆ K

end IndexGeometry.TOP05.ThomFunctor.Exterior.CellularFiltration
