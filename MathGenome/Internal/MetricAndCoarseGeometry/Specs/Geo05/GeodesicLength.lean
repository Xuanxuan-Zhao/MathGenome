import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic

/-! Segment length and the forward implications from geodesicity in C01.02. -/

open unitInterval

namespace Specs.Geo05.GeodesicLength

universe u

def SegmentLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : _root_.Geo05.SegmentSpec.GeodesicSegment x y),
    Curves.lengthValue p.val.extend 0 1 = edist x y

def SegmentMidpoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : _root_.Geo05.SegmentSpec.GeodesicSegment x y)
    (t : I), (t : ℝ) = 1 / 2 →
    dist x (p.val t) = dist x y / 2 ∧ dist (p.val t) y = dist x y / 2

def LengthSpaceOfGeodesic : Prop :=
  ∀ {X : Type u} [MetricSpace X], _root_.Geo05.SegmentSpec.Geodesic X →
    Intrinsic.lengthSpaceValue X

def ExactMidpointsOfGeodesic : Prop :=
  ∀ {X : Type u} [MetricSpace X], _root_.Geo05.SegmentSpec.Geodesic X →
    Intrinsic.hasExactMidpointsValue X

end Specs.Geo05.GeodesicLength
