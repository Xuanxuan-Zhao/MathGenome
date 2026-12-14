import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PointwiseInjectivity

set_option autoImplicit false

namespace Geo0701Specs.InjectivityContinuous

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData
open Geo0701Specs.InjectivityRadius

universe u

/-- C02.10: the pointwise injectivity radius is continuous as an extended-valued
function on a connected complete Riemannian manifold of positive dimension. -/
def continuousType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    Continuous (injAtValue g F)

end Geo0701Specs.InjectivityContinuous
