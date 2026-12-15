import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.IntrinsicMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! The local curvature hypotheses used in C04.05. -/

set_option autoImplicit false

open scoped ENNReal Topology

namespace Geo05.LocalUpperSpec

universe u

def MetricPropertyType := ∀ (X : Type u) [MetricSpace X], Prop

/-- Each point has a neighborhood that is CAT(0) for its finite intrinsic metric.
The intrinsic distance uses the ambient-length infimum over curves in the neighborhood.
The separate copy carries the intrinsic metric, while the neighborhood subtype in
the distance formula carries the restricted ambient metric. -/
def locallyCATZero (X : Type u) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, U ∈ 𝓝 x ∧
    (∀ p q : U, Specs.Geo05.Intrinsic.intrinsicDistValue p q < ⊤) ∧
    ∃ m : MetricSpace (Specs.Geo05.IntrinsicMetric.Copy U),
      (∀ p q : Specs.Geo05.IntrinsicMetric.Copy U,
        m.toEDist.edist p q = Specs.Geo05.Intrinsic.intrinsicDistValue p.point q.point) ∧
      @ComparisonSpec.cat 0 (Specs.Geo05.IntrinsicMetric.Copy U) m

/-- Every sufficiently small positive open ball is CAT(0) in the restricted
ambient metric and contains every ambient segment between its points. -/
def hasConvexCATZeroBalls (X : Type u) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
    ComparisonSpec.cat 0 (Metric.ball x r) ∧ SegmentSpec.GeodesicConvex (Metric.ball x r)

end Geo05.LocalUpperSpec
