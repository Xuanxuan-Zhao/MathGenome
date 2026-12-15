import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic

namespace Specs.Geo05.LengthMidpoints

universe u

/-- Every length space admits midpoints of every positive error. -/
def ApproximateMidpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    Intrinsic.lengthSpaceValue X → Intrinsic.hasApproximateMidpointsValue X

end Specs.Geo05.LengthMidpoints
