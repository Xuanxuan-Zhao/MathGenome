import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bochner

open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
  IndexGeometry.GEO12.MetricVariation

namespace Specs.IndexGeometry.GEO12
/-- D04.A02, solving for the time derivative of the defect to include interval endpoints. -/
def localConjugateHeat : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → IsFlow g I → ∀ (τ : ℝ → ℝ) (f : ℝ → M → ℝ),
    (∀ t ∈ I, 0 < τ t) → (∀ t ∈ I, HasDerivWithinAt τ (-1) I t) →
    ConjugateHeat g I (fun t => density (τ t) (f t)) →
    ∀ t ∈ I, ∀ x : M,
    let S : Two M := fun y u w => ricci (g t) y u w + hess (g t) (f t) y u w -
      (g t).g y u w / (2 * τ t)
    let D := fun s => defect (g s) (τ s) (f s)
    HasDerivWithinAt (fun s => D s x)
      (-laplacian (g t) (D t) x + scalar (g t) x * D t x +
        2 * τ t * pair (g t) S S x * density (τ t) (f t) x) I t
end Specs.IndexGeometry.GEO12
