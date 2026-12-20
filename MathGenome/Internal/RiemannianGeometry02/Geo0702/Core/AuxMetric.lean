import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AuxMetric
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData (SmoothManifold)

universe u

/-- A smooth positive-definite tangent metric exists in every dimension. -/
theorem exists_riemannianMetric
    {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M) : Nonempty (P202.MetricData.RiemannianMetric S) := by
  let T := P202.MetricData.tangentRealization S
  let topology := T.space.topology
  exact SmoothManifolds.BundleMetrics.exists_smoothFiberMetric T.space.bundle

end Geo0702
