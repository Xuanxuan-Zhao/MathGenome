import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFiniteData

set_option autoImplicit false

namespace Specs.Geo05.KLowerStability

universe u v

/-- A common lower curvature bound passes to a limit of finite distance data. -/
def cbbOfFiniteDistanceApproximationType : Prop :=
  ∀ (k : ℝ) (XSeq : ℕ → Type u) (X : Type v)
    [∀ i, MetricSpace (XSeq i)] [MetricSpace X],
    Specs.Geo05.FiniteDistanceApproximation XSeq X →
    (∀ i, _root_.Geo05.ComparisonSpec.cbb k (XSeq i)) →
    _root_.Geo05.ComparisonSpec.cbb k X

end Specs.Geo05.KLowerStability
