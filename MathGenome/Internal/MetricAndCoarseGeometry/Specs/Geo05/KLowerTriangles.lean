import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare

/-! Flat lower comparison for all pairs of labelled side points. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KLowerTrianglesSpec

universe u

/-- A metric space satisfies flat lower triangle comparison if each pair of
points on the sides of each chosen triangle is at least its model distance apart. -/
def LowerTriangleComparison (X : Type u) [MetricSpace X] : Prop :=
  ∀ (T : SegmentSpec.GeodesicTriangle X) (i j : Fin 3) (s t : I),
    ComparisonSpec.modelSideDistance 0 T.v i j s t ≤
      dist ((T.side i).val s) ((T.side j).val t)

def LowerTriangleComparisonType := ∀ (X : Type u) [MetricSpace X], Prop

def reverseSquaredDistanceComparison_iff_lowerTriangleComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    (KSquareSpec.ReverseSquaredDistanceComparison X ↔ LowerTriangleComparison X)

end Geo05.KLowerTrianglesSpec
