import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorGaps
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_4

namespace PC2D1.TOP01
open CantorGaps

def smallGapPathsSpec : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] (g : cantorSet → X), UniformContinuous g →
    ∃ h : ∀ i : Index, lo i ∈ cantorSet ∧ hi i ∈ cantorSet,
    ∃ p : ∀ i : Index, Path (g ⟨lo i, (h i).1⟩) (g ⟨hi i, (h i).2⟩),
      ∀ N : ℕ, 1 ≤ N → ∃ τ : ℝ, 0 < τ ∧ ∀ i : Index, hi i - lo i < τ →
        Metric.diam (Set.range (p i)) < (1 / 2 : ℝ) ^ N

end PC2D1.TOP01
