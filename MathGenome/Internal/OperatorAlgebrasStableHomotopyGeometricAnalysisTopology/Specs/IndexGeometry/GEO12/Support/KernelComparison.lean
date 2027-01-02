import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.KernelComparison
open RicciFlow Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M

def nonnegativeSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ u, ConjugateHeat g (Icc a b) u → (∀ x, 0 ≤ u b x) →
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x

def normalizedSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (V : ∀ t, Volume (g t)) (u : ℝ → M → ℝ), ConjugateHeat g (Ico a b) u →
    (∀ t ∈ Ico a b, (∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1) →
    ∀ t ∈ Ico a b, Normalized (V t) (u t)

end IndexGeometry.GEO12.KernelComparison
