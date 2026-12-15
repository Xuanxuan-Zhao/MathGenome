import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GeodesicLength

/-! Geodesic joins and the induced path metric for the CAT(0) gluing construction. -/

set_option autoImplicit false

open Metric Set

namespace Geo05.GlueJoinSpec

universe u v w

/-- A cross-piece geodesic runs through a minimizing seam point and agrees with
unit-speed segments in the original pieces before and after the seam. -/
def crossSegment : Prop :=
  ∀ {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    ∀ {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
      SegmentSpec.GeodesicConvex (range i) → SegmentSpec.GeodesicConvex (range j) →
      ∀ (x : X) (y : Y), ∃ (a : A) (p : SegmentSpec.UnitSegment x (i a))
        (q : SegmentSpec.UnitSegment (j a) y)
        (r : SegmentSpec.UnitSegment (toGlueL hi hj x) (toGlueR hi hj y)),
        dist (toGlueL hi hj x) (toGlueR hi hj y) = dist x (i a) + dist (j a) y ∧
        (∀ (t : SegmentSpec.ArcInterval (toGlueL hi hj x) (toGlueR hi hj y))
          (s : SegmentSpec.ArcInterval x (i a)),
          (t : ℝ) = (s : ℝ) → r.val t = toGlueL hi hj (p.val s)) ∧
        (∀ (t : SegmentSpec.ArcInterval (toGlueL hi hj x) (toGlueR hi hj y))
          (s : SegmentSpec.ArcInterval (j a) y),
          (t : ℝ) = dist x (i a) + (s : ℝ) → r.val t = toGlueR hi hj (q.val s))

/-- The glued metric admits a segment between every ordered pair. -/
def geodesic : Prop :=
  ∀ {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    ∀ {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
      SegmentSpec.GeodesicConvex (range i) → SegmentSpec.GeodesicConvex (range j) →
      SegmentSpec.Geodesic (GlueSpace hi hj)

/-- The glued metric equals the infimum of lengths of paths in the quotient. -/
def lengthSpace : Prop :=
  ∀ {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    ∀ {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
      SegmentSpec.GeodesicConvex (range i) → SegmentSpec.GeodesicConvex (range j) →
      _root_.Specs.Geo05.Intrinsic.lengthSpaceValue (GlueSpace hi hj)

end Geo05.GlueJoinSpec
