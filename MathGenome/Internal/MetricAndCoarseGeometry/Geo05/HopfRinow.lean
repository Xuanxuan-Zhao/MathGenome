import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MetricProperness
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProperGeodesic

namespace Geo05

universe u

/-- Every complete locally compact length space is proper and geodesic. -/
theorem metric_hopfRinow {X : Type u} [MetricSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] (hX : LengthSpace X) : ProperSpace X ∧ Geodesic X := by
  let hProper : ProperSpace X := properSpace_of_complete_locallyCompact_lengthSpace hX
  exact ⟨hProper, geodesic_of_proper_lengthSpace hX⟩

end Geo05
