import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalSegments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The endpoint homeomorphism in the simply connected case of C04.05. -/

namespace Geo05.EndpointHomeoSpec

universe u

/-- The endpoint evaluation on based constant-speed local geodesics, with
the uniform metric, is a homeomorphism onto the ambient space. -/
def endpointHomeomorph : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ o : X, ∃ e : LocalSegmentSpec.LocalGeodesic o ≃ₜ X,
      ∀ c, e c = LocalSegmentSpec.LocalGeodesic.endpoint c

end Geo05.EndpointHomeoSpec
