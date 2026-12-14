import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Basic.ENNReal.Real

/-! The lengths entering C02.10 use the smooth closed geodesics also used in
D03.14. The infimum in C02.10 ranges over all such geodesics. -/

set_option autoImplicit false

namespace Geo0701.Specs.ClosedGeodesics

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open scoped ENNReal

universe u

abbrev IsClosedGeodesicType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    Connection (tangentBundle S) → ℝ → (ℝ → Phase S) → Prop

/-- A positive period of an all-time geodesic with nonconstant position.
The connection in the Riemannian application is Levi–Civita. -/
def isClosedGeodesic : IsClosedGeodesicType.{u} :=
  fun {_} {_} [_] {S} C P q =>
    0 < P ∧ IsGeodesicOn S C Set.univ q ∧ Function.Periodic q P ∧
      ∃ s t : ℝ, (q s).1 ≠ (q t).1

abbrev ClosedGeodesicLengthType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → ℝ → (ℝ → Phase S) → ℝ

/-- The Riemannian length traced over one specified period. -/
noncomputable def closedGeodesicLength : ClosedGeodesicLengthType.{u} :=
  fun {_} {_} [_] {_} g P q =>
    ∫ t in (0 : ℝ)..P, tangentNorm g (q t).1 (q t).2

abbrev IsUnitClosedGeodesicType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → ℝ → (ℝ → Phase S) → Prop

def isUnitClosedGeodesic : IsUnitClosedGeodesicType.{u} :=
  fun {_} {_} [_] {_} g C P q =>
    isClosedGeodesic C P q ∧ ∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = 1

abbrev ClosedGeodesicLengthsType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → Set ℝ≥0∞

/-- Every positive period is allowed, including periods of multiple traversals. -/
def closedGeodesicLengths : ClosedGeodesicLengthsType.{u} :=
  fun {_} {_} [_] {S} g C =>
    {L | ∃ (P : ℝ) (q : ℝ → Phase S),
      isClosedGeodesic C P q ∧ ENNReal.ofReal (closedGeodesicLength g P q) = L}

abbrev EllType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → ℝ≥0∞

/-- The extended nonnegative infimum of the lengths of nonconstant closed geodesics. -/
noncomputable def ell : EllType.{u} :=
  fun {_} {_} [_] {_} g C => sInf (closedGeodesicLengths g C)

def ell_eq_top_of_no_closed_geodesicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    (¬ ∃ (P : ℝ) (q : ℝ → Phase S), isClosedGeodesic C P q) → ell g C = ⊤

end Geo0701.Specs.ClosedGeodesics
