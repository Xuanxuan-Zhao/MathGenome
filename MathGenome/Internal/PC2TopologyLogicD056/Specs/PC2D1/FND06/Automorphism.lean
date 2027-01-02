import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.GroupTheory.Perm.Basic

namespace PC2D1.FND06.Automorphism.Expected
universe u

def generator : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (F : ℕ → Setoid X),
    (∀ x y, (F 0).r x y ↔ x = y) →
    (∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y) →
    (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) →
    (∀ n x, Set.Finite {y | (F n).r x y}) →
    ∃ T : Equiv.Perm X, Measurable T ∧ Measurable T.symm ∧
      ∀ x y, (∃ n, (F n).r x y) ↔ ∃ k : ℤ, (T ^ k) x = y

end PC2D1.FND06.Automorphism.Expected
