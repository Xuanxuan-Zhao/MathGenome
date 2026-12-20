import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SmoothMetrics

set_option autoImplicit false

namespace Specs.Geo0702.Core.AuxMetric

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)

universe u

/-- Every smooth manifold admits a smooth positive-definite metric on its tangent bundle. -/
def ExistsRiemannianMetric : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M), Nonempty (P202.MetricData.RiemannianMetric S)

end Specs.Geo0702.Core.AuxMetric
