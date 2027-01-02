import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeExpFamily

noncomputable section
open Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.ExponentialData
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry
def coefficientFamiliesType : Prop :=
  ∀ {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim),
    o ∈ c.val.source → Tendsto s.x atTop (𝓝 o) → Tendsto (components s c) atTop (𝓝 W) →
    ∀ {δ : ℝ}, 0 < δ → ∀ d : ℕ → ModelChart M.dim .euclidean M,
    (∀ j, IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ (d j)) →
    let L := fun j (i : Fin M.dim) (x : M) => (d j x).val i
    (∀ i k, Represents s c o W (fun j z =>
      Geometry.d (L j i) (expPoint s j z) (gradient g₀ (L j k) (expPoint s j z)))) ∧
    (∀ k, Represents s c o W (fun j z => laplacian g₀ (L j k) (expPoint s j z)))
end IndexGeometry.GEO12.Yamabe.NormalFamily
