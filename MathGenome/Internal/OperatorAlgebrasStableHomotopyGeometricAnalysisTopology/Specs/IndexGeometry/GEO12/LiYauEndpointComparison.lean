import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

open IndexGeometry.GEO12
open scoped Manifold ContDiff
namespace Specs.IndexGeometry.GEO12

def endpointComparison : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M), Closed M → 1 ≤ M.dim →
    ConnectedSpace M → (∀ x v, 0 ≤ Geometry.ricci g x v v) →
    ∀ u : ℝ → M → ℝ, Heat.ScalarSolves g u → (∀ t, 0 < t → ∀ x, 0 < u t x) →
    ∀ (n : ℕ) (a b : ℝ), 0 < a → a < b → (∀ x, u a x ≤ (n : ℝ)) →
      (∀ r ∈ Set.Ioo a b, ∀ x : M,
        ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod M.model) (modelWithCornersSelf ℝ ℝ)
          ∞ (Function.uncurry u) (r,x)) →
      ∀ x, u b x ≤ (n : ℝ)

end Specs.IndexGeometry.GEO12
