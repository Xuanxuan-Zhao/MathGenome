import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Path

namespace PC2D1.TOP01

def uniformlySmallPathsSpec : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X],
    (∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ a b : X, dist a b < η →
      ∃ p : Path a b, Metric.diam (Set.range p) < r) ∧
    (PreconnectedSpace X → ∀ a b : X, Nonempty (Path a b))

end PC2D1.TOP01
