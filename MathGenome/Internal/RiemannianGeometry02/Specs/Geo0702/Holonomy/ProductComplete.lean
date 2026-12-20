import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductMetric

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ProductComplete

open SmoothManifolds.AtlasData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open P202.MetricData (RiemannianMetric)
open P202.CompletenessData (LengthMetricComplete)

universe u

/-- The Riemannian product of connected complete manifolds is connected and
complete in its length metric. The dimensions are unrestricted. -/
def ProductComplete : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace M] [ConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {P : SmoothManifold (n + m) .euclidean (M × N)}
    (hP : IsOrdinaryProduct S T P)
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P},
    HasProductPairing hP g h G →
    LengthMetricComplete g → LengthMetricComplete h →
    ConnectedSpace (M × N) ∧ LengthMetricComplete G

end Specs.Geo0702.Holonomy.ProductComplete
