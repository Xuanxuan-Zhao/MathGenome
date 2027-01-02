import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Sep
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.Expected

/-- Lemma 2.14 in the supremum metric on continuous maps. -/
def smallFibers : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), DimValue.DimLE X n →
    CompleteSpace C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) ∧
    ∀ (e : ℝ) (he : 0 < e), IsOpen (Sep X n e he) ∧ Dense (Sep X n e he)

end PC2D1.TOP01.Expected
