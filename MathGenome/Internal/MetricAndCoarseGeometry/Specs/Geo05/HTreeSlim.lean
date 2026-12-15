import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison

/-! Zero slimness of tripod triangles and the MathGenome metric-tree interface. -/

namespace Geo05.HTreeSlimSpec

universe u

def uniformlySlim_zero_of_isRealTree : Prop :=
  ∀ {X : Type u} [MetricSpace X], TreeSpec.IsRealTree X → HSlimSpec.UniformlySlim X 0

def isMetricTree_of_isRealTree : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X],
    TreeSpec.IsRealTree X → LinearAlgebraicGroups.Geometry.IsMetricTree X

end Geo05.HTreeSlimSpec
