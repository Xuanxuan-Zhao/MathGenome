import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

namespace Geo05.HZeroTreeSpec

universe u

/-- A geodesic metric space with zero four-point error is a real tree. -/
def isRealTree_of_fourPoint_zero : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    HSlimSpec.FourPoint X 0 → TreeSpec.IsRealTree X

end Geo05.HZeroTreeSpec
