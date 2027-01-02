import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_01

open scoped Manifold ContDiff Topology
open MeasureTheory Metric Set Filter
namespace IndexGeometry.GEO12.HarmonicDisk

def removalRegularityType : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
      (u : Plane → N) (c : Plane) (r : ℝ), 0 < r →
      ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (ball c r \ {c}) →
      (∀ x ∈ ball c r \ {c}, tension h u x = 0) →
      IntegrableOn (density h u) (ball c r \ {c}) →
      ∀ K γ : ℝ, 0 < K → 0 < γ →
      (∀ᶠ y in 𝓝[≠] c, Real.sqrt (2 * density h u y) ≤ K * dist y c ^ (γ - 1)) →
      ∃ v : Plane → N, EqOn v u (ball c r \ {c}) ∧
        ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v (ball c r) ∧
        ∀ x ∈ ball c r, tension h v x = 0

end IndexGeometry.GEO12.HarmonicDisk
