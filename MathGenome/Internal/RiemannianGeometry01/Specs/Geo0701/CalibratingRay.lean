import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineLimits

set_option autoImplicit false

namespace Specs.Geo0701.CalibratingRay

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.ExponentialData P202.CutTimeData

universe u

/-- Through every point there is a unit radial ray along which the forward
Busemann function decreases by the elapsed time. -/
def existsCalibratingRayType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
    LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (q : ℝ → Phase S), GeodesicLines.isUnitLineValue g C hC q →
    ∀ x : M, ∃ v : UnitDirection g x, ∀ s : ℝ, 0 ≤ s →
      LineLimits.busemannValue g q true (fiberExponential F x (s • v.val)) =
        LineLimits.busemannValue g q true x - s

end Specs.Geo0701.CalibratingRay
