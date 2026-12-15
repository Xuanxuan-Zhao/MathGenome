import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProductMetric

/-! The square-sum product assertion of C04.04. -/

set_option autoImplicit false

namespace Geo05.KProductsSpec

universe u v

/-- Every finite square-sum product of CAT(0) spaces is CAT(0). -/
def cat_zero_finiteProduct : Prop :=
  ∀ {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, MetricSpace (X i)],
    (∀ i, ComparisonSpec.cat 0 (X i)) →
      ComparisonSpec.cat 0 (Specs.Geo05.ProductMetric.finiteProductValue X)

end Geo05.KProductsSpec
