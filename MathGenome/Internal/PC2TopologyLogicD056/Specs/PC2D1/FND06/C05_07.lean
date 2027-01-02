import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01

namespace PC2D1.FND06.C05_07.Expected
open PC2D1.FND05.SequenceTrees Spaces C04_01

def price : Prop :=
  ∃ P : Set (Cantor × (Bool × Baire)), IsClosed P ∧ dom P = Set.univ ∧
    (¬ ∃ G, MeasurableSet G ∧ IsUniformization P G) ∧
    (¬ ∃ f : Cantor → Bool × Baire, Measurable f ∧ ∀ x, (x, f x) ∈ P) ∧
    StandardBorelSpace P ∧
    ∃ E : Setoid P, MeasurableSet {p : P × P | E.r p.1 p.2} ∧ Smooth E ∧
      ¬ ∃ T : Set P, MeasurableSet T ∧ ∀ p : P, ∃! q : P, q ∈ T ∧ E.r p q

end PC2D1.FND06.C05_07.Expected
