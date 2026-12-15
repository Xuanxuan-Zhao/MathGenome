import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

namespace Geo05.TreeDimensionSpec

universe u

/-- A geodesic metric space of asymptotic dimension at most zero is bounded. -/
def bounded_of_geodesic_asdimLE_zero : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    SegmentSpec.Geodesic X → Specs.Geo05.AsdimLE X 0 → Bornology.IsBounded (Set.univ : Set X)

/-- The exact dimension assertion in C05.04 for unbounded real trees. -/
def realTree_asdim_eq_one : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    TreeSpec.IsRealTree X → ¬ Bornology.IsBounded (Set.univ : Set X) → Specs.Geo05.asdim X = 1

end Geo05.TreeDimensionSpec
