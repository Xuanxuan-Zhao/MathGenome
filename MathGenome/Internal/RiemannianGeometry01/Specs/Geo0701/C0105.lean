import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP

set_option autoImplicit false

namespace Specs.Geo0701.C0105

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.VectorFieldData SmoothManifolds.IntegralCurveData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
open _root_.D13Unified (OpenTimeInterval)
open Set

universe u

/-- The smooth spray has the Christoffel coordinate law in every tangent chart.
Its integral curves are exactly the tangent lifts of geodesics. -/
def spray_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S)),
    ∃ G : SmoothField (tangentStructure (phaseManifold S)),
      HasSprayCoordinates S C G ∧
      ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
        IsIntegralCurveOn G I.carrier q ↔ IsGeodesicOn S C I.carrier q

/-- Every initial phase gives a geodesic on a maximal open time interval. -/
def maximal_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (w : Phase S),
    ∃ (I : OpenTimeInterval) (q : ℝ → Phase S), P202.GeodesicData.IsMaximalThrough S C w I q

/-- Uniqueness means equality of the time domains and equality of both phase
components throughout that domain. -/
def maximal_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (w : Phase S) (I J : OpenTimeInterval) (q r : ℝ → Phase S),
    P202.GeodesicData.IsMaximalThrough S C w I q → P202.GeodesicData.IsMaximalThrough S C w J r →
      I.carrier = J.carrier ∧ EqOn q r I.carrier

def family_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S)),
    ∃ F : CurveFamily (Phase S), P202.GeodesicData.IsMaximalFamily S C F

/-- The phase-valued flow is smooth in time and initial phase on its open
maximal domain. The position map also has its own smoothness clause. -/
def domain_open_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), P202.GeodesicData.IsMaximalFamily S C F →
      IsOpen (flowDomain F) ∧
      ∀ z ∈ flowDomain F, FlowSmoothAt (phaseManifold S) F z ∧ PositionSmoothAt S F z

/-- The original time is a * t + b and the new velocity is a times the
original velocity at that time. The formula also applies when a = 0. -/
def affine_geodesicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (I : Set ℝ) (q : ℝ → Phase S) (a b : ℝ),
    IsGeodesicOn S C I q →
      IsGeodesicOn S C (affineDomain I a b) (affineCurve S q a b)

def maximal_affineType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (w : Phase S) (I : OpenTimeInterval) (q : ℝ → Phase S),
    P202.GeodesicData.IsMaximalThrough S C w I q → ∀ (a b : ℝ), a ≠ 0 → b ∈ I.carrier →
      ∃ J : OpenTimeInterval,
        J.carrier = affineDomain I.carrier a b ∧
        P202.GeodesicData.IsMaximalThrough S C (affineCurve S q a b 0) J (affineCurve S q a b)

def zero_maximalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S)) (p : M),
    P202.GeodesicData.IsMaximalThrough S C ⟨p, 0⟩ OpenTimeInterval.whole (constantCurve S p)

def constant_speedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
        tangentNorm g (q s).1 (q s).2 = tangentNorm g (q t).1 (q t).2

end Specs.Geo0701.C0105
