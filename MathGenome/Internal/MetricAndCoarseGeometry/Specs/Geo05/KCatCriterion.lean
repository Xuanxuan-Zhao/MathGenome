import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare

/-! The CAT(0) squared-distance and midpoint criteria of C04.02. -/

set_option autoImplicit false

namespace Geo05.KCatCriterionSpec

universe u

/-- On a geodesic metric space, CAT(0) is equivalent to the squared-distance inequality. -/
def cat_zero_iff_squaredDistanceComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    (ComparisonSpec.cat 0 X ↔ KSquareSpec.SquaredDistanceComparison X)

/-- It suffices to test the inequality at segment midpoints. -/
def cat_zero_iff_midpointComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    (ComparisonSpec.cat 0 X ↔ KSquareSpec.MidpointComparison X)

/-- At curvature zero, the geodesic existence condition applies to every pair. -/
def geodesic_of_cat_zero : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X → SegmentSpec.Geodesic X

/-- The squared-distance inequality follows from CAT(0) alone. -/
def squaredDistanceComparison_of_cat_zero : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X →
    KSquareSpec.SquaredDistanceComparison X

end Geo05.KCatCriterionSpec
