import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace IndexGeometry.GEO12.YamabeGraphApproximation
open Sobolev Geometry YamabeRegular
local instance (M : Manifold) : MeasurableSpace M := borel M

def criticalSobolevType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : DensityMeasure d), IsFiniteMeasure ν.μ →
  ∀ (u : M → ℝ) (G : TangentField M), HasH1Gradient g ν u G →
  let p : ℝ := 2 * M.dim / (M.dim - 2 : ℝ)
  MemLp u (ENNReal.ofReal p) ν.μ

def fastApproximationType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : DensityMeasure d), IsFiniteMeasure ν.μ →
  ∀ (u : M → ℝ) (G : TangentField M), HasH1Gradient g ν u G →
  let p : ℝ := 2 * M.dim / (M.dim - 2 : ℝ)
  ∃ (v : ℕ → M → ℝ) (e : ℕ → ℝ),
    (∀ j, ScalarOn M univ (v j)) ∧ (∀ j, 0 < e j ∧ e j ≤ 1) ∧ Tendsto e atTop (𝓝 0) ∧
    let f := fun j x => (v j x - u x) / e j
    let h := fun j x => let Z := G x - gradient g (v j) x
                        Real.sqrt (g.g x Z Z)
    (∀ j, AEStronglyMeasurable (f j) ν.μ) ∧ (∀ j, AEStronglyMeasurable (h j) ν.μ) ∧
    (∑' j, eLpNorm (f j) (ENNReal.ofReal p) ν.μ) ≠ ⊤ ∧
    (∑' j, eLpNorm (h j) 2 ν.μ) ≠ ⊤

end IndexGeometry.GEO12.YamabeGraphApproximation
