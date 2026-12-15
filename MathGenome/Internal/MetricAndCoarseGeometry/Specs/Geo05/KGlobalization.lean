import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

set_option autoImplicit false

namespace Geo05.GlobalizationSpec

universe u

/-- A complete geodesic metric space with local ambient CBB(0) comparison
satisfies global CBB(0) comparison. -/
def cbb_of_locallyCBB : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    SegmentSpec.Geodesic X → ComparisonSpec.locallyCBB 0 X → ComparisonSpec.cbb 0 X

end Geo05.GlobalizationSpec
