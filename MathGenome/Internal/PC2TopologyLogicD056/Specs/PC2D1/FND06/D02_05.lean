import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_06

namespace PC2D1.FND06.D02_05.Expected
universe u

def disappearingMarkers : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) → (∀ x, Set.Infinite {y | E x y}) →
    ∃ A : ℕ → Set X, Antitone A ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ n x, ∃ y ∈ A n, E x y) ∧ (⋂ n, A n) = ∅

end PC2D1.FND06.D02_05.Expected
