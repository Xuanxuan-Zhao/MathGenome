import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeExpFamily

open Filter MeasureTheory
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.BundleOperationsData
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry
def densityFamilyType : Prop :=
  ∀ {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim),
    o ∈ c.val.source → Tendsto s.x atTop (𝓝 o) → Tendsto (components s c) atTop (𝓝 W) →
    ∃ J : ℕ → Flat M.dim → ℝ, Represents s c o W J ∧ (∀ᶠ j in atTop, J j 0 = 1) ∧
      ∀ (j : ℕ) (f : M → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
        Measurable (fun z => f (expPoint s j z) * J j z) ∧
        (∫⁻ z, ENNReal.ofReal (f (expPoint s j z) * J j z)) ≤ ENNReal.ofReal (integral P g₀ f)
end IndexGeometry.GEO12.Yamabe.NormalFamily
