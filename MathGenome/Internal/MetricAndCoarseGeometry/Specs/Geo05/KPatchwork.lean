import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.SegmentLaws

/-! Triangle comparison from local CAT(0) balls and a continuous ruling. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KPatchworkSpec

open SegmentSpec

universe u

/-- A triangle ruled by a continuous family of radial geodesics has upper
comparison in a uniquely geodesic space with convex CAT(0) metric balls. -/
def upperComparison_of_continuous_radial : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    (∀ a b : X, Nonempty (GeodesicSegment a b) ∧ Subsingleton (GeodesicSegment a b)) →
    (∀ x : X, ∃ r : ℝ, 0 < r ∧ GeodesicConvex (Metric.ball x r) ∧
      ComparisonSpec.cat 0 (Metric.ball x r)) →
    ∀ (T : GeodesicTriangle X) (radial : ∀ s : I,
      GeodesicSegment (T.v 0) ((T.side 1).val s)),
      Continuous (fun st : I × I => (radial st.1).val st.2) →
      ComparisonSpec.upperComparison 0 T

end Geo05.KPatchworkSpec
