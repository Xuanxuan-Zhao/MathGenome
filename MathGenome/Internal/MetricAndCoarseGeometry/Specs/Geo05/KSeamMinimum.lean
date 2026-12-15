import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! Attainment of the cross-piece distance in CAT(0) gluing. -/

set_option autoImplicit false

namespace Geo05.SeamMinimumSpec

universe u v w

/-- The infimum of the route lengths through a nonempty complete convex seam is attained. -/
def exists_seam_minimum : Prop :=
  ∀ {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    ∀ (i : A → X) (j : A → Y), Isometry i → Isometry j →
      SegmentSpec.GeodesicConvex (Set.range i) → SegmentSpec.GeodesicConvex (Set.range j) →
      ∀ (x : X) (y : Y), ∃ a : A,
        dist x (i a) + dist y (j a) =
          sInf (Set.range fun b : A => dist x (i b) + dist y (j b))

end Geo05.SeamMinimumSpec
