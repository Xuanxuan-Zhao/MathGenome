import Mathlib.Topology.MetricSpace.ProperSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

namespace Specs.Geo05.HopfRinow

universe u

/-- Metric Hopf–Rinow (C01.03). -/
def ProperAndGeodesic : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X],
    Intrinsic.lengthSpaceValue X → ProperSpace X ∧ _root_.Geo05.SegmentSpec.Geodesic X

end Specs.Geo05.HopfRinow
