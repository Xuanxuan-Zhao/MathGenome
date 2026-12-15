import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

set_option autoImplicit false

namespace Geo05.LengthGlobalizationSpec

universe u

/-- The length-space consequence of C04.09. -/
def cbb_of_locallyCBB_lengthSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X →
      ComparisonSpec.locallyCBB 0 X → ComparisonSpec.cbb 0 X

end Geo05.LengthGlobalizationSpec
