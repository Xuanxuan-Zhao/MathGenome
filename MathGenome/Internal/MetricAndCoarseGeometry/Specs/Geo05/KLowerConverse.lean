import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare

/-! The flat lower comparison converse of C04.08. -/

namespace Geo05.LowerConverseSpec

universe u

/-- Reverse squared-distance comparison on all segments implies the four-point
lower curvature bound in a geodesic metric space. -/
def cbb_zero_of_reverseSquaredDistanceComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    SegmentSpec.Geodesic X → KSquareSpec.ReverseSquaredDistanceComparison X →
    ComparisonSpec.cbb 0 X

end Geo05.LowerConverseSpec
