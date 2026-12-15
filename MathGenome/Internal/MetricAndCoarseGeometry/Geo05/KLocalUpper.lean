import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.IntrinsicMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper

/-! Local CAT(0) for the intrinsic metric and the convex small-ball property. -/

set_option autoImplicit false

namespace Geo05

universe u

@[inherit_doc LocalUpperSpec.locallyCATZero]
abbrev LocallyCATZero (X : Type u) [MetricSpace X] : Prop :=
  LocalUpperSpec.locallyCATZero X

@[inherit_doc LocalUpperSpec.hasConvexCATZeroBalls]
abbrev HasConvexCATZeroBalls (X : Type u) [MetricSpace X] : Prop :=
  LocalUpperSpec.hasConvexCATZeroBalls X

end Geo05
