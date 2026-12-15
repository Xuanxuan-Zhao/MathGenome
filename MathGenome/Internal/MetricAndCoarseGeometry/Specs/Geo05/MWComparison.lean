import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDirac
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerTriangles

/-! Nonnegative curvature comparison for the quadratic Wasserstein space (D03.07). -/

set_option autoImplicit false

namespace Geo05.Specs.MWComparison

open MCouplings

universe u

/-- For a nonempty compact geodesic base, the Dirac map preserves distances and
flat lower comparison is equivalent on the base and its quadratic Wasserstein
space. The comparisons are given in squared-distance, full triangle and
four-point form. The metric on the law copy is characterized by its distance. -/
def comparison : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Nonempty X], SegmentSpec.Geodesic X →
    ∀ (m : MetricSpace (wassersteinSpaceValue X)),
      letI := m
      (∀ a b : wassersteinSpaceValue X,
        dist a b = w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
      Isometry (MDirac.diracValue : X → wassersteinSpaceValue X) ∧
      (KSquareSpec.ReverseSquaredDistanceComparison (wassersteinSpaceValue X) ↔
        KSquareSpec.ReverseSquaredDistanceComparison X) ∧
      (KLowerTrianglesSpec.LowerTriangleComparison (wassersteinSpaceValue X) ↔
        KLowerTrianglesSpec.LowerTriangleComparison X) ∧
      (ComparisonSpec.cbb 0 (wassersteinSpaceValue X) ↔ ComparisonSpec.cbb 0 X)

end Geo05.Specs.MWComparison
