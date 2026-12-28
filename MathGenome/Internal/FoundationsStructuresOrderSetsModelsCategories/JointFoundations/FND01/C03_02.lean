import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CountableCoding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CountableSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C05_03
import Mathlib.Data.Rat.Encodable

namespace JointFoundations.FND01.C03_02

universe u v

theorem finite_or_countablyInfinite :
    ∀ X : Type u, Nonempty (X ↪ ℕ) →
      (∃ n : ℕ, Nonempty (X ≃ Fin n)) ∨ Nonempty (X ≃ ℕ) := by
  rintro X ⟨e⟩
  exact countableSizes X ⟨e, e.injective⟩

theorem iff_sequence :
    ∀ X : Type u, Nonempty X →
      (Nonempty (X ↪ ℕ) ↔ ∃ s : ℕ → X, Function.Surjective s) := by
  intro X h
  rw [← countableSequence X h]
  constructor
  · rintro ⟨e⟩
    exact ⟨e, e.injective⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, hf⟩⟩

theorem sigma_of_embeddings :
    ∀ {I : Type u} {A : I → Type v}, (I ↪ ℕ) →
      (∀ i, A i ↪ ℕ) → Nonempty ((Σ i, A i) ↪ ℕ) := by
  intro I A e f
  obtain ⟨c, _⟩ := CountableCoding.sigmaCoding e f
  exact ⟨c⟩

theorem union_of_embeddings :
    ∀ {I : Type u} {X : Type v} (A : I → Set X), (I ↪ ℕ) →
      (∀ i, ↥(A i) ↪ ℕ) → Nonempty (↥(⋃ i, A i) ↪ ℕ) := by
  intro I X A e f
  obtain ⟨c, _⟩ := CountableCoding.unionCoding A e f
  exact ⟨c⟩

theorem sigma_countable :
    ∀ {I : Type u} {A : I → Type v}, Nonempty (I ↪ ℕ) →
      (∀ i, Nonempty (A i ↪ ℕ)) → Nonempty ((Σ i, A i) ↪ ℕ) := by
  exact @CountableCoding.sigmaCountable

theorem union_countable :
    ∀ {I : Type u} {X : Type v} (A : I → Set X), Nonempty (I ↪ ℕ) →
      (∀ i, Nonempty (↥(A i) ↪ ℕ)) → Nonempty (↥(⋃ i, A i) ↪ ℕ) := by
  exact @CountableCoding.unionCountable

theorem finite_product :
    ∀ (I : Type u) (A : I → Type v), Finite I →
      (∀ i, Nonempty (A i ↪ ℕ)) → Nonempty (((i : I) → A i) ↪ ℕ) := by
  intro I A hI h
  obtain ⟨f, hf⟩ := countableFiniteProduct I A hI (by
    intro i
    obtain ⟨e⟩ := h i
    exact ⟨e, e.injective⟩)
  exact ⟨⟨f, hf⟩⟩

theorem integer_countable :
    Nonempty (IntegerPairs.Z ↪ ℕ) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ℤ
  exact ⟨⟨f ∘ IntegerPairs.equivInt, hf.comp IntegerPairs.equivInt.injective⟩⟩

theorem rational_countable :
    Nonempty (C05_03.Q ↪ ℕ) := by
  obtain ⟨e, _⟩ := C05_03.rational_model.{0}
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ℚ
  exact ⟨⟨f ∘ e, hf.comp e.injective⟩⟩

end JointFoundations.FND01.C03_02
