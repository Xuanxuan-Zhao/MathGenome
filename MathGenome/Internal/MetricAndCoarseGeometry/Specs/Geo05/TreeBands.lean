import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Asdim

namespace Geo05.TreeBandSpec

universe u

/-- The upper bound in C05.04, including empty and bounded real trees. -/
def realTree_asdimLE_one : Prop :=
  ∀ {X : Type u} [MetricSpace X], TreeSpec.IsRealTree X → Specs.Geo05.AsdimLE X 1

end Geo05.TreeBandSpec
