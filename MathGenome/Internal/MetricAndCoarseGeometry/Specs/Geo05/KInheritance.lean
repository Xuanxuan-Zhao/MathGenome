import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSplitBound

set_option autoImplicit false

open unitInterval

namespace Geo05.InheritanceSpec

open SegmentSpec SplitBoundSpec

universe u

/-- Comparison for a chosen triangle follows from comparison for both triangles
obtained by cutting a chosen side and joining the cut point to the opposite vertex. -/
def upperComparison_of_split : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y p : X}
    (xy : GeodesicSegment x y) (yp : GeodesicSegment y p) (px : GeodesicSegment p x)
    (s : I) (pz : GeodesicSegment p (xy.val s)),
    ComparisonSpec.upperComparison 0 (firstTriangle xy s px pz) →
    ComparisonSpec.upperComparison 0 (secondTriangle xy s yp pz) →
    ComparisonSpec.upperComparison 0 (triangle xy yp px)

end Geo05.InheritanceSpec
