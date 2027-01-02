import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.SupportDistribution
open IndexGeometry.GEO12.OrdinaryChartCalculus

namespace IndexGeometry.GEO12.OrdinaryChartSupports

def Geometric (M : Manifold) (g : ℝ → RiemannianMetric M) (T b : ℝ) (p : M) : Prop :=
  ∀ t x, RegularDomain T b p t x →
    ∃ (J : Set ℝ) (U : Set M) (B : ℝ), IsOpen J ∧ t ∈ J ∧ IsOpen U ∧ x ∈ U ∧ 0 < B ∧
    ∀ u ∈ J, ∀ y ∈ U, RegularDomain T b p u y →
    ∃ f : M → ℝ, ScalarOn M U f ∧ f y = ordinary g b p u y ∧
      (∀ z ∈ U, ordinary g b p u z ≤ f z) ∧
      (∀ z ∈ U, ∀ v : Tangent M z, |MetricVariation.hess (g u) f z v v| ≤ B * (g u).g z v v) ∧
      2 * laplacian (g u) f y ≤ gradSq (g u) f y - scalar (g u) y +
        (M.dim - ordinary g b p u y) / (b-u)

def remainder {M : Manifold} (g : ℝ → RiemannianMetric M) (b : ℝ) (p a : M)
    (z : Domain 1 M.dim) : ℝ :=
  -scalar (g (z.1 0)) ((extChartAt M.model a).symm z.2) +
    (M.dim - lift a (ordinary g b p) z) / (b - z.1 0)
end IndexGeometry.GEO12.OrdinaryChartSupports

namespace Specs.IndexGeometry.GEO12.OrdinaryChartSupports
open _root_.IndexGeometry.GEO12.OrdinaryChartSupports

def contacts : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → Geometric M g T b p → ∀ a : M,
  let U := patch p a b
  let G := field g a
  let u := lift a (ordinary g b p)
  let r := remainder g b p a
  (∀ z ∈ U, ∃ A : ℝ, ∀ᶠ w in 𝓝 z, w ∈ U →
    ∃ f : V M.dim → ℝ, touches u w f ∧ (∀ᶠ y in 𝓝 w.2, ContDiffAt ℝ ∞ f y) ∧
      ∀ i j, |dx (fun y => dx f y j) w.2 i| ≤ A + ∑ k, A * |dx f w.2 k|) ∧
  ContinuousOn r U ∧
  ∀ᵐ z ∂volume.restrict U, ∃ f : V M.dim → ℝ, touches u z f ∧ ContDiffAt ℝ ∞ f z.2 ∧
    traceHess G f z ≤ (pairing G u u z + r z) / 2
end Specs.IndexGeometry.GEO12.OrdinaryChartSupports
