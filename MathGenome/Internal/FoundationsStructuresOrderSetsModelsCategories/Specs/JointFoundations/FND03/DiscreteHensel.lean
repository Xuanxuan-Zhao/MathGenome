import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.Algebra.Order.Hom.Monoid

namespace JointFoundations.FND03.Valued.Laws
universe u

/-- Sequential completeness for the valuation, with thresholds in its finite group. -/
def discreteHensel : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K) (_ : Gamma A ≃+o ℤ),
    (∀ s : ℕ → K,
      (∀ g : Gamma A, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ↑g ≤ value A (s m - s n)) →
      ∃ x : K, ∀ g : Gamma A, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ↑g ≤ value A (s n - x)) →
    Henselian A

end JointFoundations.FND03.Valued.Laws
