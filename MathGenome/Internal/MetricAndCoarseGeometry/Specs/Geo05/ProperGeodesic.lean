import Mathlib.Topology.MetricSpace.ProperSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

namespace Specs.Geo05.ProperGeodesic

universe u

/-- Every proper length space admits a unit-speed geodesic between every pair. -/
def GeodesicOfProperLengthSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X],
    Intrinsic.lengthSpaceValue X → _root_.Geo05.SegmentSpec.Geodesic X

end Specs.Geo05.ProperGeodesic
