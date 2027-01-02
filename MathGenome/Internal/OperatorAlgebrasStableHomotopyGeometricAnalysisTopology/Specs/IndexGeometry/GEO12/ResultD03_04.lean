import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeAttain

open MeasureTheory
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Conformal
local instance d03_04MeasurableSpace (M : Manifold) : MeasurableSpace M := borel M

def resultD03_04 : Prop :=
  ∀ M : Manifold, Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) μ, Volume g μ → yamabe g μ < sphereY M.dim →
  ∃ u : M → ℝ, ScalarOn M Set.univ u ∧ (∀ x, 0 < u x) ∧
    H1 g μ u (gradient g u) ∧ (∫ x, |u x| ^ p M.dim ∂μ) = 1 ∧
    IsLeast (yamabeValues g μ) (quotient g μ u (gradient g u)) ∧
    quotient g μ u (gradient g u) = yamabe g μ ∧
    (∀ x, -a M.dim * laplacian g u x + scalar g x * u x =
      yamabe g μ * u x ^ (p M.dim - 1)) ∧
    ∃ h : RiemannianMetric M, Change g h u ∧ ∀ x, scalar h x = yamabe g μ

end Specs.IndexGeometry.GEO12
