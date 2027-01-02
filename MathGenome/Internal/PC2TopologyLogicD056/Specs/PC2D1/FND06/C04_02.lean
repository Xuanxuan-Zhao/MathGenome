import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01

namespace PC2D1.FND06.C04_02.Expected
open C04_01
universe u

def representatives : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    (∀ x, {y | E.r x y}.Countable) →
    (Smooth E ↔ ∃ T : Set X, MeasurableSet T ∧ ∀ x, ∃! y, y ∈ T ∧ E.r x y) ∧
    (Smooth E ↔ ∃ s : X → X, Measurable s ∧
      (∀ x y, E.r x y → s x = s y) ∧ ∀ x, E.r (s x) x)

end PC2D1.FND06.C04_02.Expected
