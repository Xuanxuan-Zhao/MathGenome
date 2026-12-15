import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGlobalization
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HopfRinow

set_option autoImplicit false

namespace Geo05

universe u

/-- Local CBB(0) comparison globalizes in a complete locally compact length space. -/
theorem cbb_of_locallyCBB_lengthSpace {X : Type u} [MetricSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] (hLength : LengthSpace X) (hLocal : LocallyCBB 0 X) :
    CBB 0 X :=
  cbb_of_locallyCBB (metric_hopfRinow hLength).2 hLocal

end Geo05
