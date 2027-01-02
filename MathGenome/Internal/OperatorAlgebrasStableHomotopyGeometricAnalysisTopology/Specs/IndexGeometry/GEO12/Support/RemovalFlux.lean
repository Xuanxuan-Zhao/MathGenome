import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_02

open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.HarmonicDisk IndexGeometry.GEO12.Neck

def Specs.IndexGeometry.GEO12.removalFlux : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
      (v : Plane → N) (a : ℝ),
      ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v (slab (Ioi a)) →
      (∀ t ∈ Ioi a, Function.Periodic (fun θ => v (pt t θ)) period) →
      (∀ x ∈ slab (Ioi a), HarmonicDisk.tension h v x = 0) →
      ∀ s ∈ Ioi a, ∀ t ∈ Ioi a, (∫ θ in Icc (0 : ℝ) period, square h v 0 (pt s θ) - square h v 1 (pt s θ)) = (∫ θ in Icc (0 : ℝ) period, square h v 0 (pt t θ) - square h v 1 (pt t θ))
