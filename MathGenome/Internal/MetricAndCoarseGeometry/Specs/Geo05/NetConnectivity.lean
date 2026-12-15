import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetGraph
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped NNReal

namespace Geo05.NetConnectivitySpec

universe u

/-- The graph of a positive-radius net in a nonempty geodesic space is connected. -/
def connected : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ≥0} {V : Set X},
    SegmentSpec.Geodesic X → 0 < r → Specs.Geo05.IsNet r Set.univ V →
      (NetGraphSpec.graph (r : ℝ) V).Connected

/-- Subdivision bounds the number of edges by the natural ceiling of the scaled distance. -/
def graphDist_le_ceil : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ≥0} {V : Set X},
    SegmentSpec.Geodesic X → 0 < r → Specs.Geo05.IsNet r Set.univ V →
      ∀ v w : V, NetGraphSpec.graphDist (r : ℝ) V v w ≤
        ⌈dist v.val w.val / (r : ℝ)⌉₊

/-- Each edge contributes at most three times the net radius in the ambient metric. -/
def dist_le_graphDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} {V : Set X},
    (NetGraphSpec.graph r V).Connected →
      ∀ v w : V, dist v.val w.val ≤ 3 * r * (NetGraphSpec.graphDist r V v w : ℝ)

/-- The graph distance gives the affine lower bound on ambient distance. -/
def scaled_graphDist_sub_one_le_dist : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ≥0} {V : Set X},
    SegmentSpec.Geodesic X → 0 < r → Specs.Geo05.IsNet r Set.univ V →
      ∀ v w : V, (r : ℝ) * ((NetGraphSpec.graphDist (r : ℝ) V v w : ℝ) - 1) ≤
        dist v.val w.val

end Geo05.NetConnectivitySpec
