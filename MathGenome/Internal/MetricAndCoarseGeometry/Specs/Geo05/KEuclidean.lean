import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

set_option autoImplicit false

namespace Geo05.EuclideanSpec

/-- The usual Euclidean metric satisfies CAT(0) in every finite dimension. -/
def euclidean_cat0 : Prop :=
  ∀ n : ℕ, ComparisonSpec.cat 0 (EuclideanSpace ℝ (Fin n))

end Geo05.EuclideanSpec
