import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A02

noncomputable section
open MeasureTheory
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
  IndexGeometry.GEO12.MetricVariation

namespace Specs.IndexGeometry.GEO12
local instance (M : Manifold) : MeasurableSpace M := borel M

/-- The derivative formula and rigidity at every time of equality, including
one-sided derivatives on nondegenerate intervals. -/
def perelmanEntropy : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → IsFlow g I → ∀ (V : ∀ t, Volume (g t)) (τ : ℝ → ℝ) (f : ℝ → M → ℝ),
    (∀ t ∈ I, 0 < τ t) → (∀ t ∈ I, HasDerivWithinAt τ (-1) I t) →
    ConjugateHeat g I (fun t => density (τ t) (f t)) →
    (∀ t ∈ I, Normalized (V t) (density (τ t) (f t))) →
    ∀ t ∈ I,
    let S : Two M := fun x u w => ricci (g t) x u w + hess (g t) (f t) x u w -
      (g t).g x u w / (2 * τ t)
    let W := fun s => entropy (g s) (V s) (τ s) (f s)
    let rate := 2 * τ t * ∫ x, pair (g t) S S x * density (τ t) (f t) x ∂(V t).measure.μ
    HasDerivWithinAt W rate I t ∧
      ((rate = 0 ∨ (I.Nontrivial ∧ HasDerivWithinAt W 0 I t)) →
        ∀ x u w, ricci (g t) x u w + hess (g t) (f t) x u w =
          (g t).g x u w / (2 * τ t))
end Specs.IndexGeometry.GEO12
