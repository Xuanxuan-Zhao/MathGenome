import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import Mathlib.Topology.MetricSpace.Bounded

namespace PC2D1.TOP01.Expected
universe u v

def lebesgueNumber : Prop :=
  ∀ {X : Type u} {ι : Type v} [MetricSpace X] [CompactSpace X]
    (U : ι → Set X), Covers.OpenCover U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set X, S.Nonempty → Metric.diam S < δ → ∃ i, S ⊆ U i

end PC2D1.TOP01.Expected
