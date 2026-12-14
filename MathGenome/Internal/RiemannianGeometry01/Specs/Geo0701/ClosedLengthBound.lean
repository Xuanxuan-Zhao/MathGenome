import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.HopfRinow
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius

set_option autoImplicit false

namespace Specs.Geo0701.ClosedLengthBound

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData
open Geo0701Specs.InjectivityRadius (injValue)
open Geo0701.Specs.ClosedGeodesics (isClosedGeodesic closedGeodesicLength ell)
open scoped ENNReal

universe u

/-- Each positive-period nonconstant closed geodesic gives an upper bound
on the global injectivity radius by half of its length over that period. -/
def injLeHalfClosedLength : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    LengthMetricComplete g → 0 < n →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (P : ℝ) (q : ℝ → Phase S), isClosedGeodesic C P q →
      injValue g F ≤ ENNReal.ofReal (closedGeodesicLength g P q / 2)

/-- The bound for the infimum of all closed geodesic lengths, with the empty
infimum interpreted in the extended nonnegative reals. -/
def twoMulInjLeEll : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    LengthMetricComplete g → 0 < n →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      2 * injValue g F ≤ ell g C

def injLeHalfEll : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    LengthMetricComplete g → 0 < n →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      injValue g F ≤ ell g C / 2

end Specs.Geo0701.ClosedLengthBound
