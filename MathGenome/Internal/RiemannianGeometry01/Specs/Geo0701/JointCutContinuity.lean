import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitTangent

/-! Joint continuity and positivity of the cut time in GEO-07-01, C02.10. -/

set_option autoImplicit false
open scoped ENNReal

namespace Geo0701Specs.JointCutContinuity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData
open Geo0701Specs.UnitTangent

universe u

/-- The joint cut time takes values in the positive extended half-line. -/
def positiveType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ w : unitTangentValue g, 0 < jointCutValue g F w

/-- The order topology on the positive extended half-line is the subspace
topology from `ℝ≥0∞`. This formulation includes continuity at infinite cut times. -/
def continuousType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    letI := unitTangentTopologyValue g
    Continuous (jointCutValue g F)

end Geo0701Specs.JointCutContinuity
