import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFiniteData

set_option autoImplicit false

namespace Specs.Geo05.KUpperStability

universe u v

/-- An upper curvature bound passes to a geodesic limit under approximation
of all finite distance matrices. -/
def catOfFiniteDistanceApproximationType : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v}
    [∀ n, MetricSpace (XSeq n)] [MetricSpace X] {k : ℝ},
    Geo05.SegmentSpec.Geodesic X →
    FiniteDistanceApproximation XSeq X →
    (∀ n, Geo05.ComparisonSpec.cat k (XSeq n)) →
    Geo05.ComparisonSpec.cat k X

end Specs.Geo05.KUpperStability
