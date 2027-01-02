import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

open scoped Manifold ContDiff
open IndexGeometry.GEO12
namespace Specs.IndexGeometry.GEO12

def interiorRegularity : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M), Closed M → 1 ≤ M.dim →
    ConnectedSpace M → (∀ x v, 0 ≤ Geometry.ricci g x v v) →
    ∀ u : ℝ → M → ℝ, Heat.ScalarSolves g u → (∀ t, 0 < t → ∀ x, 0 < u t x) →
    ∀ t : ℝ, 0 < t → (∃ n : ℕ, t ∈ interior {r : ℝ | ∀ y : M, u r y ≤ (n : ℝ)}) →
    ∀ x : M, ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod M.model)
      (modelWithCornersSelf ℝ ℝ) ∞ (Function.uncurry u) (t,x)

end Specs.IndexGeometry.GEO12
