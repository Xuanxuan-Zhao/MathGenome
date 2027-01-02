import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ConnectionTimeDerivative

namespace Specs.IndexGeometry.GEO12.HessianTimeDerivative

def hessianRate : Prop := ∀ {M : Manifold} {g : ℝ → RiemannianMetric M}
    {I : Set ℝ}, Convex ℝ I → IsFlow g I → ∀ f : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (I ×ˢ Set.univ) →
    ∀ t ∈ I, ∀ ft : M → ℝ, (∀ x, HasDerivWithinAt (fun s => f s x) (ft x) I t) →
    ∀ (x : M) (u v : Tangent M x),
    HasDerivWithinAt
      (fun s => (g s).g x (leviCivita (g s) (gradient (g s) (f s)) x u) v)
      ((g t).g x (leviCivita (g t) (gradient (g t) ft) x u) v -
        d (f t) x (rate (g t) (fun y a b => -2 * ricci (g t) y a b) x u v)) I t

end Specs.IndexGeometry.GEO12.HessianTimeDerivative
