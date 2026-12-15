import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

/-! The metric-tree clause of GEO-05 C04.02. -/

namespace Geo05.KTreeSpec

universe u

/-- Every real tree satisfies the upper curvature comparison at curvature zero. -/
def cat_zero_of_isRealTree : Prop :=
  ∀ {X : Type u} [MetricSpace X], TreeSpec.IsRealTree X → ComparisonSpec.cat 0 X

end Geo05.KTreeSpec
