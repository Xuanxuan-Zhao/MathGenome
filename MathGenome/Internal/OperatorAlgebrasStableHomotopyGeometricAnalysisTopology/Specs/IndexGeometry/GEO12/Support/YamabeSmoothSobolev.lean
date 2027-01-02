import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.YamabeSmoothSobolev
local instance (M : Manifold) : MeasurableSpace M := borel M

def smoothSobolevType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : Sobolev.DensityMeasure d), IsFiniteMeasure ν.μ →
  let p : ℝ := 2 * M.dim / (M.dim - 2 : ℝ)
  ∃ A : ℝ, 0 < A ∧ ∀ v : M → ℝ, ScalarOn M univ v →
    let e := fun x => g.g x (Geometry.gradient g v x) (Geometry.gradient g v x)
    MemLp v (ENNReal.ofReal p) ν.μ ∧ Integrable e ν.μ ∧
    eLpNorm (fun x => (v x)^2) (ENNReal.ofReal (p/2)) ν.μ ≤
      ENNReal.ofReal (A * ((∫ x, (v x)^2 ∂ν.μ) + ∫ x, e x ∂ν.μ))

end IndexGeometry.GEO12.YamabeSmoothSobolev
