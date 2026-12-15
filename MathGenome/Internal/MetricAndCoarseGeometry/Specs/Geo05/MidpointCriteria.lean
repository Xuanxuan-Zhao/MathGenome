import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! The two midpoint characterizations in C01.02. -/

namespace Specs.Geo05.MidpointCriteria

universe u

/-- A complete metric space is a length space exactly when every pair has
an approximate midpoint for every positive error. -/
def LengthSpaceIffApproximateMidpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    Intrinsic.lengthSpaceValue X ↔ Intrinsic.hasApproximateMidpointsValue X

/-- A complete metric space is geodesic exactly when every pair has
a midpoint of error zero. -/
def GeodesicIffExactMidpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    _root_.Geo05.SegmentSpec.Geodesic X ↔ Intrinsic.hasExactMidpointsValue X

end Specs.Geo05.MidpointCriteria
