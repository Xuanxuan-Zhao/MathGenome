import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact

noncomputable section
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12.KernelLimit
open RicciFlow Geometry KernelCompact
local instance (M : Manifold) : MeasurableSpace M := borel M

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (V : ∀ t, Volume (g t)) (_q : M) (w : ℕ → ℝ → M → ℝ),
  (∀ i, ConjugateHeat g (Icc a b) (w i)) →
  (∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1) →
  ∃ (σ : ℕ → ℕ) (u : ℝ → M → ℝ), StrictMono σ ∧ ConjugateHeat g (Ico a b) u ∧
    (∀ t ∈ Ico a b, (∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1) ∧
    (∀ t ∈ Ico a b, ∀ φ : M → ℝ, ScalarOn M univ φ →
      Tendsto (fun i => test V (w (σ i)) φ t) atTop (𝓝 (test V u φ t))) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ Ico a b, b-t ≤ δ →
      ∀ x, u t x ≤ C * (b-t)^(-(M.dim : ℝ)/2)

end IndexGeometry.GEO12.KernelLimit
