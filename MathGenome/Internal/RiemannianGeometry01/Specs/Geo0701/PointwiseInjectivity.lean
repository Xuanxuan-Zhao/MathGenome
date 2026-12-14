import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutTime

set_option autoImplicit false

namespace Specs.Geo0701.PointwiseInjectivity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CutTimeData
open Geo0701Specs.InjectivityRadius
open scoped ENNReal

universe u

/-- The open exponential ball can reach the first cut time as its radius. -/
def diffeoBallIffLeCutTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r : ℝ), 0 < r →
      (DiffeoBallValue g F p r ↔ ∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v)

/-- The pointwise injectivity radius is positive and is the attained minimum
of the extended cut times on the unit sphere. -/
def injAtMinimum : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ p : M, 0 < injAtValue g F p ∧
      ∃ v : UnitDirection g p, injAtValue g F p = cutTime g F p v ∧
        ∀ w : UnitDirection g p, cutTime g F p v ≤ cutTime g F p w

/-- At finite injectivity radius the open tangent ball of that radius
is itself an exponential diffeomorphism ball. -/
def diffeoBallAtInjAt : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    0 < n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ p : M, injAtValue g F p ≠ ⊤ → DiffeoBallValue g F p (injAtValue g F p).toReal

end Specs.Geo0701.PointwiseInjectivity
