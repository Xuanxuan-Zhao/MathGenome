import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction
import Mathlib.Topology.Order.Basic

/-! The triangle chosen near the perimeter supremum in D02.04. -/

namespace Geo05.HNearMaximumSpec

open Filter Set SegmentSpec HSlimSpec HSlimFunctionSpec
open scoped Topology

universe u

/-- Unbounded sublinear perimeter slimness supplies a nearly maximizing triangle.
Its distinguished side has label zero, from (a) to (b). -/
def exists_near_maximum_triangle : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X →
    Tendsto (fun t : ℝ => slimnessFunction X t / t) atTop (𝓝 0) →
    ¬ BddAbove (slimnessFunction X '' Ici 0) →
    ∃ (μ : ℝ) (T : GeodesicTriangle X) (δ : ℝ) (x y : X),
      0 < μ ∧ T.perimeter ≤ μ ∧ δ = triangleSlimness T ∧
      1 ≤ δ ∧ slimnessFunction X μ ≤ δ + 1 ∧
      x ∈ triangleSide T 0 ∧ y ∈ otherTriangleSides T 0 ∧
      dist x y = δ ∧ Metric.infDist x (otherTriangleSides T 0) = δ ∧
      ∀ t : ℝ, δ ≤ t → slimnessFunction X t ≤ (1 / 100 : ℝ) * t

end Geo05.HNearMaximumSpec
