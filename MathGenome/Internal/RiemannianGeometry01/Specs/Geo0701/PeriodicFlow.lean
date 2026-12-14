import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicCriticalityCorners

set_option autoImplicit false

namespace Geo0701.Specs.PeriodicFlow

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
  P202.CriticalityData P202.CurveData P202.CompletenessData
open Set
open scoped ENNReal

universe u

/-- For an all-time geodesic, a period in position is a period of the full
phase, and a single return to the initial phase suffices. -/
def periodic_iff_returnType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S)) (q : ℝ → Phase S) (P : ℝ),
    IsGeodesicOn S C univ q →
    (Function.Periodic (fun t => (q t).1) P ↔ Function.Periodic q P) ∧
    (Function.Periodic q P ↔ q P = q 0)

/-- Smooth position and actual tangent lift across every time, including any
seam of a periodic parametrization. -/
def smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S)) (q : ℝ → Phase S),
    IsGeodesicOn S C univ q →
    SmoothCurveOn S (fun t => (q t).1) univ ∧
      SmoothFieldAlongOn S (fun t => (q t).1) (fun t => (q t).2) univ

def speed_posType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ (q : ℝ → Phase S), IsGeodesicOn S C univ q →
    (∃ s t : ℝ, (q s).1 ≠ (q t).1) →
    0 < tangentNorm g (q 0).1 (q 0).2 ∧
      ∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = tangentNorm g (q 0).1 (q 0).2

/-- The metric speed integral and the length of a piecewise C¹ restriction
both give speed times the length of the parameter interval. -/
def length_eq_speed_mulType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ (q : ℝ → Phase S), IsGeodesicOn S C univ q →
    ∀ P : ℝ, 0 < P →
      let a := tangentNorm g (q 0).1 (q 0).2
      ClosedGeodesics.closedGeodesicLength g P q = a * P ∧
        ∃ c : PiecewiseC1Curve S 0 P, EqOn c (fun t => (q t).1) (Icc 0 P) ∧
          length g c = a * P

/-- The original geodesic evaluated at time t/a, with its velocity divided
by a, is unit speed and has a period equal to the original length. -/
def unit_reparametrizationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ (P : ℝ) (q : ℝ → Phase S),
    ClosedGeodesics.isClosedGeodesic C P q →
    let a := tangentNorm g (q 0).1 (q 0).2
    ClosedGeodesics.isUnitClosedGeodesic g C (a * P) (affineCurve S q a⁻¹ 0) ∧
      ClosedGeodesics.closedGeodesicLength g P q = a * P

def lengths_eq_unit_periodsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C →
    ClosedGeodesics.closedGeodesicLengths g C =
      {L : ℝ≥0∞ | ∃ (P : ℝ) (q : ℝ → Phase S),
        ClosedGeodesics.isUnitClosedGeodesic g C P q ∧ ENNReal.ofReal P = L}

/-- For any maximal geodesic family on a connected complete manifold, the
positive periods of unit geodesics are precisely the unit phase return times. -/
def unit_period_iff_flow_returnType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ P : ℝ,
      (∃ q : ℝ → Phase S, ClosedGeodesics.isUnitClosedGeodesic g C P q) ↔
        0 < P ∧ ∃ w : Phase S, tangentNorm g w.1 w.2 = 1 ∧ F.curve w P = w

end Geo0701.Specs.PeriodicFlow
