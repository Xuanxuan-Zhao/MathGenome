import Mathlib.MeasureTheory.MeasurableSpace.Defs

namespace Specs.PC2D1.FND06

/-- The envelope criterion in FND06-C03-05, for the operation of FND06-C02-03.
The small-set hypotheses use only countable unions and measurability
of every subset of a small set. -/
def measurableSet_suslin_of_hulls : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (Small : Set X → Prop),
    (∀ f : ℕ → Set X, (∀ n, Small (f n)) → Small (⋃ n, f n)) →
    (∀ S T : Set X, Small S → T ⊆ S → MeasurableSet T) →
    (∀ E : Set X, ∃ H : Set X, MeasurableSet H ∧ E ⊆ H ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ H \ E → Small B) →
    ∀ A : List ℕ → Set X, (∀ s, MeasurableSet (A s)) →
      MeasurableSet (⋃ a : ℕ → ℕ, ⋂ n : ℕ, A ((List.range n).map a))

end Specs.PC2D1.FND06
