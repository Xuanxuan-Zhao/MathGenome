import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarLeibniz
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarGeometric

universe u

namespace IndexGeometry.TOP05.Cobar

theorem algebra : CobarSpec.algebra.{u} := algebraCore

theorem degreeZero : CobarSpec.degreeZero.{u} := degreeZeroCore

theorem resolution : CobarSpec.resolution.{u} := resolutionCore

/-- Concatenation gives the product on the first page of the sphere tower.
On cycles the geometric product and concatenation differ by a first
boundary, so the transfer keeps the later pages and filtered product. -/
theorem sphereProduct : CobarSpec.sphereProduct.{u} := by
  intro P E R comm F
  refine ⟨attachIso F, ?_⟩
  obtain ⟨D, V, I, J, U, B, q, first, square, compare⟩ := CobarGeometric.geometric comm F
  obtain ⟨M, realizes, ⟨page⟩⟩ := WordProduct.firstPage I J
  obtain ⟨eval, same⟩ := compare M realizes
  have law := WordProduct.leibniz I J M realizes page
  let T : TowerRealizationSpec.Pair D D D (localMul F) :=
    { w := B.w
      q := q
      «over» := B.over
      left := B.left
      right := B.right
      square := square
      initial := first.trans B.first }
  let product := CobarGeometric.Transfer.pairing B T M eval same page law
  exact ⟨D, V, I, J, U, product, realizes⟩

end IndexGeometry.TOP05.Cobar
