import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Sep

namespace PC2D1.TOP01

/-- The openness part of Lemma 2.14, independent of the dimension bound. -/
def SeparateOpenProp : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (e : ℝ) (he : 0 < e), IsOpen (Sep X n e he)

end PC2D1.TOP01
