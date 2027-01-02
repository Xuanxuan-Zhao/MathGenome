import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_02

namespace PC2D1.FND06.Hypersmooth
open C04_01
universe u

def Expected.hyperfinite_of_hypersmooth : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    (∀ x, {y | E.r x y}.Countable) →
    (∃ R : ℕ → Setoid X, Monotone R ∧
      (∀ n, MeasurableSet {p : X × X | (R n).r p.1 p.2}) ∧
      (∀ n, Smooth (R n)) ∧ ∀ x y, E.r x y ↔ ∃ n, (R n).r x y) →
    ∃ F : ℕ → Setoid X, Monotone F ∧
      (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) ∧
      (∀ n x, {y | (F n).r x y}.Finite) ∧ ∀ x y, E.r x y ↔ ∃ n, (F n).r x y

end PC2D1.FND06.Hypersmooth
