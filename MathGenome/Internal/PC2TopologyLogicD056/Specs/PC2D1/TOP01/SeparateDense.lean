import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Sep
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.Expected
universe u

def separateDense : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), DimValue.DimLE X n → ∀ (e : ℝ) (he : 0 < e)
    (f : C(X, EuclideanSpace ℝ (Fin (2 * n + 1)))) (η : ℝ), 0 < η →
      ∃ g ∈ Sep X n e he, dist f g ≤ 2 * η / 3

end PC2D1.TOP01.Expected
