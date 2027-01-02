import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open scoped ContDiff
namespace IndexGeometry.GEO12.D04GammaSmooth.Spec
open Geometry

/-- Joint smoothness of the connection coefficients in a fixed chart. -/
def gamma_smooth : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {G : ℝ → RiemannianMetric M},
    RicciFlow.SmoothMetrics G Set.univ → ∀ (a : M) (i j : Fin M.dim)
      (t : ℝ) (q : Model M), q ∈ (Sobolev.chart a).target →
    ContDiffAt ℝ ∞ (fun p : ℝ × Model M =>
      let y := (Sobolev.chart a).symm p.2
      components a y (nabla (G p.1) (coordField a i) (coordField a j) y)) (t,q)

end IndexGeometry.GEO12.D04GammaSmooth.Spec
