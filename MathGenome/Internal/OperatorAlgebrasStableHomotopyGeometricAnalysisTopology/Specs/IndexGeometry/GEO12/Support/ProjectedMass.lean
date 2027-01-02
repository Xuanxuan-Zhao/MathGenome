import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_07

open scoped Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow IndexGeometry.GEO12.Geometry

def Specs.IndexGeometry.GEO12.projectedMassBound : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (P : ChartPartition M) (H : ℝ → M → Ambient M.dim)
    (R ε : ℝ) (T : Ambient M.dim →L[ℝ] Model M),
    let f := H (-1)
    let B := Metric.closedBall (0 : Ambient M.dim) R
    hypersurface f → 0 < R → 0 < ε →
    (∀ y, ‖WithLp.toLp 2 (T y)‖ ≤ ‖y‖) →
    Set.InjOn (T ∘ f) (f ⁻¹' B) →
    (∀ x, f x ∈ B → ∀ a : M, x ∈ (extChartAt M.model a).source →
      Real.sqrt (inducedGram f x (chartFrame a x)).det ≤ (1 + ε) *
        |(fderiv ℝ (T ∘ f ∘ (extChartAt M.model a).symm) (extChartAt M.model a x)).det|) →
    gaussianMass P H 0 0 (-1) - TangentFlow.tailMass P f R ≤ 1 + ε
