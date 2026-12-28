import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CountableSizes
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable

namespace JointFoundations.FND01

universe u v

theorem countableSizes (X : Type u) (h : ∃ f : X → ℕ, Function.Injective f) :
    (∃ n : ℕ, Nonempty (X ≃ Fin n)) ∨ Nonempty (X ≃ ℕ) := by
  rcases finite_or_infinite X with hfin | hinf
  · exact Or.inl (Finite.exists_equiv_fin X)
  · have : Countable X := ⟨h⟩
    exact Or.inr nonempty_equiv_of_countable

theorem countableSequence (X : Type u) (hne : Nonempty X) :
    (∃ f : X → ℕ, Function.Injective f) ↔ ∃ s : ℕ → X, Function.Surjective s := by
  rw [← countable_iff_exists_injective]
  exact countable_iff_exists_surjective

theorem countableFiniteProduct (I : Type u) (A : I → Type v) (hI : Finite I)
    (h : ∀ i, ∃ f : A i → ℕ, Function.Injective f) :
    ∃ code : ((i : I) → A i) → ℕ, Function.Injective code := by
  have : ∀ i, Countable (A i) := fun i => ⟨h i⟩
  exact Countable.exists_injective_nat ((i : I) → A i)

end JointFoundations.FND01
