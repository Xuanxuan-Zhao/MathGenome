import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hypersmooth
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_05

namespace PC2D1.FND06.MarkerCuts.Expected
universe u

def hyperfinite_of_automorphism : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    (∀ x, {y | E.r x y}.Countable) →
    ∀ T : Equiv.Perm X, Measurable T → Measurable (T⁻¹ : Equiv.Perm X) →
    (∀ x y, E.r x y ↔ ∃ k : ℤ, (T ^ k) x = y) →
    ∃ F : ℕ → Setoid X, Monotone F ∧
      (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) ∧
      (∀ n x, {y | (F n).r x y}.Finite) ∧ ∀ x y, E.r x y ↔ ∃ n, (F n).r x y

end PC2D1.FND06.MarkerCuts.Expected
