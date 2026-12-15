import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ScaleMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! Normalized paths and segments under positive metric rescaling. -/

open unitInterval

namespace Geo05.ScaleGeodesicSpec

open LinearAlgebraicGroups.Geometry (IsGeodesicSegment)

universe u

/-- The point correspondence induces a path equivalence and preserves the
constant-speed segment property in both directions. -/
def path_equiv : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r) (x y : X),
    let e := Scaled.equiv X r hr
    ∃ E : Path x y ≃ Path (e x) (e y),
      (∀ (p : Path x y) (t : I), E p t = e (p t)) ∧
      (∀ p : Path x y, IsGeodesicSegment (E p) ↔ IsGeodesicSegment p)

/-- The induced correspondence on segments keeps their normalized parameter. -/
def segment_equiv : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r) (x y : X),
    let e := Scaled.equiv X r hr
    ∃ E : SegmentSpec.GeodesicSegment x y ≃ SegmentSpec.GeodesicSegment (e x) (e y),
      ∀ (p : SegmentSpec.GeodesicSegment x y) (t : I), (E p).val t = e (p.val t)

/-- Every ordered pair admits a geodesic exactly when it does after rescaling. -/
def geodesic_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r),
    SegmentSpec.Geodesic (Scaled X r hr) ↔ SegmentSpec.Geodesic X

end Geo05.ScaleGeodesicSpec
