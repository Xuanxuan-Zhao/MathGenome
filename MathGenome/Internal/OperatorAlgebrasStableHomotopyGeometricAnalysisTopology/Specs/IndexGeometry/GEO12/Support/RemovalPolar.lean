import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_02

open scoped Manifold ContDiff
open Metric Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.HarmonicDisk IndexGeometry.GEO12.Neck

def Specs.IndexGeometry.GEO12.HarmonicDisk.removalPolar : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
      (u : Plane → N) (c : Plane) (r : ℝ), 0 < r →
      ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (ball c r \ {c}) →
      (∀ x ∈ ball c r \ {c}, tension h u x = 0) →
      ∃ (p : Plane → Plane) (a : ℝ),
        (∀ x : Plane, dist (p x) c = Real.exp (-(x 0))) ∧
        (∀ y ≠ c, ∃ x, p x = y) ∧
        ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ (u ∘ p) (slab (Ioi a)) ∧
        (∀ t ∈ Ioi a, Function.Periodic (fun θ => u (p (pt t θ))) period) ∧
        (∀ x ∈ slab (Ioi a), tension h (u ∘ p) x = 0) ∧
        ∀ x ∈ slab (Ioi a), Real.sqrt (2 * density h (u ∘ p) x) =
          dist (p x) c * Real.sqrt (2 * density h u (p x))
