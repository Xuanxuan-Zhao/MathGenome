import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_01

open scoped Manifold ContDiff
open MeasureTheory Metric Set
namespace IndexGeometry.GEO12.HarmonicDisk

/-- The value of the total function at the missing point is arbitrary. -/
def removal : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
    (u : Plane → N) (c : Plane) (r : ℝ), 0 < r →
    ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (ball c r \ {c}) →
    (∀ x ∈ ball c r \ {c}, tension h u x = 0) →
    IntegrableOn (density h u) (ball c r \ {c}) →
    ∃ v : Plane → N, EqOn v u (ball c r \ {c}) ∧
      ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v (ball c r) ∧
      ∀ x ∈ ball c r, tension h v x = 0

end IndexGeometry.GEO12.HarmonicDisk
