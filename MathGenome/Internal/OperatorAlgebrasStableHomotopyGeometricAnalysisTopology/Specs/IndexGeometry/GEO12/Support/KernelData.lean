import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.KernelData
open RicciFlow Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M

def positiveType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {g : RiemannianMetric M} (V : Volume g),
    ∀ U : Set M, IsOpen U → U.Nonempty → 0 < V.measure.μ U

def approximationType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {g : RiemannianMetric M} (V : Volume g) (q : M),
    ∃ u : ℕ → M → ℝ,
      (∀ i, ScalarOn M univ (u i) ∧ (∀ x, 0 ≤ u i x) ∧ (∫ x, u i x ∂V.measure.μ) = 1) ∧
      ∀ φ : M → ℝ, ScalarOn M univ φ →
        Tendsto (fun i => ∫ x, φ x * u i x ∂V.measure.μ) atTop (𝓝 (φ q))

def barrierType : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M → ∀ (g : RiemannianMetric M) (q : M),
    ∃ f : M → ℝ, ScalarOn M univ f ∧ f q = 0 ∧ (∀ x, 0 ≤ f x) ∧
      ∀ x, distance g q x ^ 2 ≤ ENNReal.ofReal (f x)

end IndexGeometry.GEO12.KernelData
