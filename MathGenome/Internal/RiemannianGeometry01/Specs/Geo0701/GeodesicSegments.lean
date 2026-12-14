import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondVariation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP

set_option autoImplicit false

namespace Specs.Geo0701.GeodesicSegments

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.CurveConnectionData P202.CurveData
  P202.GeodesicData P202.LeviCivitaData P202.MetricData P202.SecondVariationData
open _root_.D13Unified (OpenTimeInterval)
open Set

universe u


/-- The two within equations suffice for extension, including the prescribed
phase values at the two endpoints. -/
def extend_closedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    {a b : ℝ} (q : ℝ → Phase S), a < b →
    (∀ t ∈ Icc a b, HasVelocityWithinAt S (fun r => (q r).1) (Icc a b) t (q t).2) →
    (∀ t ∈ Icc a b, HasCovariantDerivativeWithinAt C (fun r => (q r).1)
      (fun r => (q r).2) (Icc a b) t 0) →
    ∃ (I : OpenTimeInterval) (r : ℝ → Phase S),
      Icc a b ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier r ∧ EqOn r q (Icc a b)

/-- A closed affine segment is exactly the position trace of an open phase
geodesic, with its one-sided tangent equal to the velocity on the whole segment. -/
def affine_iff_extensionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    {a b : ℝ} (γ : ℝ → M), a < b →
    (IsAffineGeodesicSegment C γ a b ↔
      ∃ (I : OpenTimeInterval) (q : ℝ → Phase S),
        Icc a b ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier q ∧
        EqOn q (fun t => ⟨γ t, segmentTangent S γ a b t⟩) (Icc a b))

/-- The intrinsic initial phase fixes both components on any overlap. -/
def overlap_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (I J : OpenTimeInterval) (q r : ℝ → Phase S),
    IsGeodesicOn S C I.carrier q → IsGeodesicOn S C J.carrier r →
    ∀ t ∈ I.carrier ∩ J.carrier, q t = r t → EqOn q r (I.carrier ∩ J.carrier)

/-- The length of any piecewise C¹ representative of an affine segment is
its duration times its intrinsic speed, including at either endpoint. -/
def piecewise_lengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ {a b : ℝ} (γ : PiecewiseC1Curve S a b), a < b →
      IsAffineGeodesicSegment C γ a b →
      ∀ s ∈ Icc a b, length g γ = (b - a) * tangentNorm g (γ s) (segmentTangent S γ a b s)

/-- Every affine segment has a piecewise C¹ representative of the same trace. -/
def piecewise_representativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    {a b : ℝ} (γ : ℝ → M), a < b → IsAffineGeodesicSegment C γ a b →
    ∃ c : PiecewiseC1Curve S a b, c.toFun = γ

end Specs.Geo0701.GeodesicSegments
