import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PairingAlongMaps
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeTopology
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Specs.Geo0702.Causal.AffineGeodesics

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MaximalFlowData
open _root_.P202.ConnectionData _root_.P202.MetricData _root_.P202.GeodesicData
  _root_.P202.SecondVariationData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions
open _root_.D13Unified (OpenTimeInterval)
open Set

universe u

/-- The maximal phase flow for a connection. Its tangent-bundle target records
both position and velocity, and smoothness is joint in time and initial phase. -/
def MaximalFlowType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S)),
    ∃ F : CurveFamily (Phase S),
      P202.GeodesicData.IsMaximalFamily S C F ∧ IsOpen (flowDomain F) ∧
      ∀ z ∈ flowDomain F, FlowSmoothAt (phaseManifold S) F z ∧ PositionSmoothAt S F z

/-- Uniqueness of a maximal solution is equality on its full time domain. -/
def MaximalUniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (w : Phase S)
      (I J : OpenTimeInterval) (q r : ℝ → Phase S),
    IsMaximalThrough S C w I q → IsMaximalThrough S C w J r →
      I.carrier = J.carrier ∧ EqOn q r I.carrier

/-- A change of time acts on the full maximal interval and scales velocity. -/
def MaximalAffineType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (w : Phase S)
      (I : OpenTimeInterval) (q : ℝ → Phase S),
    IsMaximalThrough S C w I q → ∀ (a b : ℝ), a ≠ 0 → b ∈ I.carrier →
      ∃ J : OpenTimeInterval, J.carrier = affineDomain I.carrier a b ∧
        IsMaximalThrough S C (affineCurve S q a b 0) J (affineCurve S q a b)

/-- A compact affine segment, with time rescaled to the unit interval, is
precisely the corresponding restriction of a maximal geodesic. The equality
includes the one-sided endpoint velocities, multiplied by the duration. -/
def CompactSegmentType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) {a b : ℝ} (γ : ℝ → M), a < b →
    let r : ℝ → Phase S := fun t => ⟨γ t, segmentTangent S γ a b t⟩
    let r₁ := affineCurve S r (b - a) a
    IsAffineGeodesicSegment C γ a b ↔
      ∃ (I : OpenTimeInterval) (q : ℝ → Phase S),
        IsMaximalThrough S C (r₁ 0) I q ∧ Icc (0 : ℝ) 1 ⊆ I.carrier ∧
        EqOn q r₁ (Icc (0 : ℝ) 1)

/-- Zero scaling gives the constant phase at the selected position. In
particular a one-point restriction is represented by a whole constant geodesic. -/
def ConstantAffineType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (q : ℝ → Phase S) (b : ℝ),
    IsMaximalThrough S C ⟨(q b).1, 0⟩ OpenTimeInterval.whole (affineCurve S q 0 b)

/-- A zero velocity at any time forces the entire phase curve on the
interval to be the constant phase with that position and zero velocity. -/
def ZeroVelocityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (I : OpenTimeInterval) (q : ℝ → Phase S),
    IsGeodesicOn S C I.carrier q → ∀ s ∈ I.carrier, (q s).2 = 0 →
      EqOn q (constantCurve S (q s).1) I.carrier

/-- A geodesic causal at one time is causal throughout, with the same
membership in each of the two time directions. -/
def CausalDirectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → ∀ s ∈ I.carrier,
      IsCausal g.toPseudoMetric (q s).2 → ∀ t ∈ I.carrier,
        IsCausal g.toPseudoMetric (q t).2 ∧
        ((q t).2 ∈ o.futureCausal (q t).1 ↔ (q s).2 ∈ o.futureCausal (q s).1) ∧
        ((q t).2 ∈ @closure _ (fiberTopology S (q t).1) (o.past (q t).1) \ {0} ↔
         (q s).2 ∈ @closure _ (fiberTopology S (q s).1) (o.past (q s).1) \ {0})

end Specs.Geo0702.Causal.AffineGeodesics
