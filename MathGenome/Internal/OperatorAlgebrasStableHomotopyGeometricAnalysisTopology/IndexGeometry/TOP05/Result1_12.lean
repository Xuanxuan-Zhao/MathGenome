import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalSquares

noncomputable section
namespace IndexGeometry.TOP05.Steenrod
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- TOP05-1.12. Use the simultaneous comparison so that the coefficients
of the power are exactly the operations satisfying Cartan and suspension. -/
theorem construction : SteenrodSpec.construction := by
  refine ⟨?_, UniversalSquares.models, UniversalSquares.lifts,
    UniversalSquares.diagonals, UniversalSquares.based⟩
  obtain ⟨ι, D, A, R, U, M, μ, u, hn, hr, hc, hw, laws, he, hi, hs, hb,
    hcompat, hcup, hcross, hcone, hu, hp, hexp⟩ := UniversalSquares.comparison
  exact ⟨⟨ι, D, A, R, U, M, μ, u, hn, hr, hc, hw, laws, he, hi, hs, hb,
    hcompat, hcup, hcross, hcone, hu, hp, hexp,
    fun X => ⟨laws.absolute_zero X 0, laws.absolute_unstable X 0⟩⟩⟩

/-- Fixed for all subsequent evaluations and compositions. -/
def squares : SteenrodSpec.Squares := Classical.choice construction.1

end IndexGeometry.TOP05.Steenrod
