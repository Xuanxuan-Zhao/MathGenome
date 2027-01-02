import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

namespace PC2D1.FND05.DenseClass.Expected
open Presentation
universe u v

def extendPrefix : Prop :=
  ∀ {M : Type u}, (ℕ ≃ M) → ∀ {k : ℕ} (p : Fin k ↪ M), (cylinder p).Nonempty

def denseClass : Prop :=
  ∀ {M : Type u}, (ℕ ≃ M) → ∀ {ι : Type v} [Countable ι]
    (C : ι → Set (ℕ ≃ M)), (∀ g, ∃ i, g ∈ C i) →
    ∃ (i : ι) (k : ℕ) (p : Fin k ↪ M),
      ∀ (l : ℕ) (q : Fin l ↪ M) (h : k ≤ l),
        (∀ a : Fin k, q (Fin.castLE h a) = p a) →
        ∃ g, g ∈ C i ∧ g ∈ cylinder q

end PC2D1.FND05.DenseClass.Expected
