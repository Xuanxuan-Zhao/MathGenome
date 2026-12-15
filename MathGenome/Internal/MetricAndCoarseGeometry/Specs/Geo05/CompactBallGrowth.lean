import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace Specs.Geo05.CompactBallGrowth

universe u

/-- In a locally compact length space, the radius of a compact closed ball
can be increased by a positive amount while retaining compactness. -/
def Growth : Prop :=
  ∀ {X : Type u} [MetricSpace X] [LocallyCompactSpace X],
    Intrinsic.lengthSpaceValue X →
    ∀ (o : X) {R : ℝ}, 0 ≤ R → IsCompact (Metric.closedBall o R) →
      ∃ δ : ℝ, 0 < δ ∧ IsCompact (Metric.closedBall o (R + δ))

end Specs.Geo05.CompactBallGrowth
