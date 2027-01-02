import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.PointedKernel
open Geometry RicciFlow

/-- The spatial and temporal lower supports at a contact may be chosen separately. -/
structure DistanceBarrier {M : Manifold} (g : ℝ → RiemannianMetric M)
    (a b : ℝ) (q : M) (c L : ℝ) (H : ℝ → M → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ)
  bounds : ∀ t ∈ Icc a b, ∀ x, H t x ∈ Icc (0 : ℝ) 1
  terminal : H b q = 1
  compact : ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc a b, ∀ x ∉ K, H t x = 0
  vanishes : ∀ t ∈ Icc a b, ∀ x, ENNReal.ofReal (3*L/2) ≤ distance (g t) q x → H t x = 0
  support : ∀ t ∈ Ioo a b, ∀ x : M, ∃ (f : M → ℝ) (u : ℝ → ℝ) (v : ℝ),
    (∃ U ∈ 𝓝 x, ScalarOn M U f) ∧ f x = H t x ∧ (∀ᶠ y in 𝓝 x, f y ≤ H t y) ∧
    HasDerivAt u v t ∧ u t = H t x ∧ (∀ᶠ s in 𝓝 t, u s ≤ H s x) ∧
    v - laplacian (g t) f x ≤ c/L

def distanceBarrierResult : Prop :=
  ∀ {M : Manifold} (q : M) (a b : ℝ), a < b → M.model.boundary M = ∅ →
    ∀ g : ℝ → RiemannianMetric M, IsFlow g (Icc a b) →
    (∀ t ∈ Icc a b, Pointed.completeMetric (g t)) →
    (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ B) →
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∃ H, DistanceBarrier g a b q c L H

end IndexGeometry.GEO12.PointedKernel
