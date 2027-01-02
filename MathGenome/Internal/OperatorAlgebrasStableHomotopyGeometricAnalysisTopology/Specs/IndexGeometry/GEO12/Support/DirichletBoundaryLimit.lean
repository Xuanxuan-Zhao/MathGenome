import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry
local instance boundaryLimitSpecMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M

def boundaryLimitSpec : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ (u : ℕ → ℝ → M → ℝ) (f : ℕ → M → ℝ),
    (∀ n, ZeroBoundary (Icc a b) D (u n)) →
    (∀ n, SmoothOnCylinder (Ico a b) D (u n)) →
    (∀ n t, t ∈ Ico a b → ∀ x ∈ D, HasDerivWithinAt (fun r => u n r x)
      (-laplacian (g t) (u n t) x + scalar (g t) x * u n t x) (Ico a b) t) →
    (∀ n t, t ∈ Ico a b → ∀ x ∈ D, 0 ≤ u n t x) →
    (∀ n t, t ∈ Ico a b → Integrable (u n t) ((V t).measure.μ.restrict D)) →
    (∀ n t, t ∈ Ico a b → (∫ x in D, u n t x ∂(V t).measure.μ) ≤ 1) →
    (∀ n, EqOn (u n b) (f n) D) →
    (∀ n, Test D (f n) ∧ (∀ x, 0 ≤ f n x) ∧ (∫ x in D, f n x ∂(V b).measure.μ) = 1) →
    (∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, tsupport (f n) ⊆ U) →
    ∀ v : ℝ → M → ℝ, (∀ t ∈ Ico a b, ∀ x ∈ D,
      Tendsto (fun n => u n t x) atTop (𝓝 (v t x))) →
    SmoothOnCylinder (Ico a b) D v →
    ∃ w, (∀ t ∈ Ico a b, EqOn (w t) (v t) D) ∧ ZeroBoundary (Ico a b) D w

end IndexGeometry.GEO12.DirichletKernels
