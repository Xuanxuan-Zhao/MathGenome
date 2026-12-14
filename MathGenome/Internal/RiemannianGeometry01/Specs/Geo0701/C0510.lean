import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull

set_option autoImplicit false

namespace Geo0701Specs.C0510

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData

universe u

/-- GEO-07-01, C05.10. For every center of a complete connected Riemannian
manifold of positive dimension, the endpoints of finite cut times have zero
Riemannian volume. The exponential is represented by any maximal geodesic
family for the Levi–Civita connection. -/
def cut_locus_nullType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ p : M, P202.CutNullData.volume g (P202.CutTimeData.cutLocus g F p) = 0

end Geo0701Specs.C0510
