import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartLengths
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KEndpointHomeo

/-! Global minimizing segments in the simply connected case of C04.05. -/

open unitInterval

namespace Geo05.GlobalJoinsSpec

universe u

open LocalSegmentSpec (LocalGeodesic)
open LocalSegmentSpec.LocalGeodesic (endpoint)

/-- The length of a based constant-speed local geodesic equals its endpoint distance. -/
def length_eq_dist : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ {o : X} (c : LocalGeodesic o), ChartLengthSpec.length c = dist o (endpoint c)

/-- Every based constant-speed local geodesic is a normalized minimizing segment. -/
def isGeodesicSegment : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ {o : X} (c : LocalGeodesic o) (s t : I),
      dist (c.val s) (c.val t) = |(s : ℝ) - (t : ℝ)| * dist o (endpoint c)

/-- From any fixed origin, every endpoint has a unique normalized segment, and
its underlying map depends continuously on the endpoint in the uniform metric. -/
def existsContinuousSegments : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ o : X, ∃ F : C(X, C(I, X)), ∀ y : X,
      (∃ p : SegmentSpec.GeodesicSegment o y, p.val.toContinuousMap = F y) ∧
      (∀ p : SegmentSpec.GeodesicSegment o y, p.val.toContinuousMap = F y)

end Geo05.GlobalJoinsSpec
