import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ConnectionTimeDerivative
namespace IndexGeometry.GEO12.RicciTimeDerivative

def divTwo {M : Manifold} (g : RiemannianMetric M) (h : Form M) : TangentField M :=
  fun x => sharp g x fun w => traceMetric g x fun u v => cov g h x u v w

end IndexGeometry.GEO12.RicciTimeDerivative

namespace Specs.IndexGeometry.GEO12.RicciTimeDerivative
open _root_.IndexGeometry.GEO12.RicciTimeDerivative

def ricciRate : Prop := ∀ {M : Manifold} {g : ℝ → RiemannianMetric M}
    {I : Set ℝ} {t : ℝ} {h : Form M},
    Convex ℝ I → SmoothMetrics g I → t ∈ I →
    (∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t) →
    ∃ L : Form M, (∀ x v w, HasDerivWithinAt (fun s => ricci (g s) x v w) (L x v w) I t) ∧
      ∀ x, traceMetric (g t) x (L x) = divergence (g t) (divTwo (g t) h) x -
        laplacian (g t) (fun y => traceMetric (g t) y (h y)) x

end Specs.IndexGeometry.GEO12.RicciTimeDerivative
