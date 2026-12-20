import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ParallelCurvature

open _root_.Geo0702
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.MetricData P202.LeviCivitaData
open P202.SecondBianchiData

universe u

/-- Parallel curvature is preserved by transport along every piecewise smooth
path, including paths whose parameter interval is a single point. -/
def TransportPreservesCurvature : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n ModelKind.euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}, IsLeviCivita g C →
    ∀ {R : CurvatureTensor S}, RepresentsCurvature C R →
    (∀ p, covariantDerivative C R p = 0) →
    ∀ {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) (X Y Z : TangentSpace S p),
      let P := Specs.Geo0702.Core.TransportData.basedTransportValue C γ
      P (R.val p X Y Z) = R.val q (P X) (P Y) (P Z)

end Specs.Geo0702.Holonomy.ParallelCurvature
