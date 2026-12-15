import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Compactness at a limiting radius in the metric Hopf–Rinow argument. -/

namespace Specs.Geo05.CompactBallLimit

universe u

/-- In a complete length space, a closed ball of positive radius is compact
if all concentric closed balls of smaller positive radius are compact. -/
def CompactAtLimit : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    Intrinsic.lengthSpaceValue X → ∀ {o : X} {R : ℝ}, 0 < R →
      (∀ r : ℝ, 0 < r → r < R → IsCompact (Metric.closedBall o r)) →
      IsCompact (Metric.closedBall o R)

end Specs.Geo05.CompactBallLimit
