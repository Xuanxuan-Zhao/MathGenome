import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Parameter and restriction laws for metric geodesics. -/

open Set unitInterval
open scoped NNReal

namespace Geo05.SegmentLawSpec

open SegmentSpec
open LinearAlgebraicGroups.Geometry (IsGeodesicSegment IsGeodesicSpace)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath reverse mapIsometry)

universe u v

def segment_equiv : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X), ∃ e : UnitSegment x y ≃ GeodesicSegment x y,
    (∀ (p : UnitSegment x y) (t : I), (e p).val t = p.val (arcParameter x y t)) ∧
    (∀ (q : GeodesicSegment x y) (t : I), (e.symm q).val (arcParameter x y t) = q.val t)

def constant_segments : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x : X),
    (∀ (p : UnitSegment x x) (r : ArcInterval x x), p.val r = x) ∧
    (∀ (q : GeodesicSegment x x) (t : I), q.val t = x)

def geodesic_iff_normalized : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X ↔ ∀ x y : X, Nonempty (GeodesicSegment x y)

def geodesic_iff_isGeodesicSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X ↔ IsGeodesicSpace X

def subpath_apply : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : GeodesicSegment x y) (s t r : I),
    (subpath p s t).val r = p.val (Icc.convexComb s t r)

def reverse_apply : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : GeodesicSegment x y) (t : I),
    (reverse p).val t = p.val (σ t)

def mapIsometry_apply : Prop :=
  ∀ {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) {x y : X} (p : GeodesicSegment x y) (t : I),
    (mapIsometry hf p).val t = f (p.val t)

def dist_source : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : GeodesicSegment x y) (t : I),
    dist x (p.val t) = (t : ℝ) * dist x y

def dist_target : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : GeodesicSegment x y) (t : I),
    dist (p.val t) y = (1 - (t : ℝ)) * dist x y

def isGeodesicSegment_of_lipschitz : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y) {L : ℝ≥0},
    LipschitzWith L p → (L : ℝ) = dist x y → IsGeodesicSegment p

end Geo05.SegmentLawSpec
