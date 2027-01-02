import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_07

open scoped Manifold Topology
open Filter Set IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow IndexGeometry.GEO12.TangentFlow

namespace Specs.IndexGeometry.GEO12

def eventualProjection : Prop :=
  ∀ {M L : Manifold} {G : ℕ → ℝ → M → Ambient M.dim} {N : ℝ → L → Ambient M.dim}
    {J : ℕ → Set ℝ}, smoothProper N → smoothLocalImmersionConvergence J G N 1 →
    singlePlane (N (-1)) → (∀ᶠ j in atTop, hypersurface (G j (-1))) →
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ T : Ambient M.dim →L[ℝ] Geometry.Model M,
      (∀ y, ‖WithLp.toLp 2 (T y)‖ ≤ ‖y‖) ∧
      Set.InjOn (T ∘ G j (-1)) (G j (-1) ⁻¹' Metric.closedBall 0 R) ∧
      ∀ x, G j (-1) x ∈ Metric.closedBall 0 R → ∀ a : M,
        x ∈ (extChartAt M.model a).source →
        Real.sqrt (inducedGram (G j (-1)) x (Geometry.chartFrame a x)).det ≤ (1+ε) *
          |(fderiv ℝ (T ∘ G j (-1) ∘ (extChartAt M.model a).symm) (extChartAt M.model a x)).det|
end Specs.IndexGeometry.GEO12
