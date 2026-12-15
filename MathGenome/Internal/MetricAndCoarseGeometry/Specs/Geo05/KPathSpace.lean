import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalSegments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper
import Mathlib.Topology.Connected.PathConnected

/-! Completeness and path connectedness of the based local-geodesic space in C04.05. -/

namespace Geo05.PathSpaceSpec

universe u

/-- Completeness for the uniform distance on based constant-speed local geodesics. -/
def completeSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
      ∀ o : X, CompleteSpace (LocalSegmentSpec.LocalGeodesic o)

/-- Initial-subpath reparametrization gives path connectedness in the uniform metric. -/
def pathConnectedSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    PathConnectedSpace (LocalSegmentSpec.LocalGeodesic o)

end Geo05.PathSpaceSpec
