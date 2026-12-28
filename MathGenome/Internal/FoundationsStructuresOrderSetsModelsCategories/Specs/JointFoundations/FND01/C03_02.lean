import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_03
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Embedding.Basic

open JointFoundations.FND01

namespace Specs.JointFoundations.FND01.C03_02

universe u v

def finite_or_countablyInfinite : Prop :=
  ∀ X : Type u, Nonempty (X ↪ ℕ) →
    (∃ n : ℕ, Nonempty (X ≃ Fin n)) ∨ Nonempty (X ≃ ℕ)

def iff_sequence : Prop :=
  ∀ X : Type u, Nonempty X →
    (Nonempty (X ↪ ℕ) ↔ ∃ s : ℕ → X, Function.Surjective s)

def sigma_of_embeddings : Prop :=
  ∀ {I : Type u} {A : I → Type v}, (I ↪ ℕ) →
    (∀ i, A i ↪ ℕ) → Nonempty ((Σ i, A i) ↪ ℕ)

def union_of_embeddings : Prop :=
  ∀ {I : Type u} {X : Type v} (A : I → Set X), (I ↪ ℕ) →
    (∀ i, ↥(A i) ↪ ℕ) → Nonempty (↥(⋃ i, A i) ↪ ℕ)

def sigma_countable : Prop :=
  ∀ {I : Type u} {A : I → Type v}, Nonempty (I ↪ ℕ) →
    (∀ i, Nonempty (A i ↪ ℕ)) → Nonempty ((Σ i, A i) ↪ ℕ)

def union_countable : Prop :=
  ∀ {I : Type u} {X : Type v} (A : I → Set X), Nonempty (I ↪ ℕ) →
    (∀ i, Nonempty (↥(A i) ↪ ℕ)) → Nonempty (↥(⋃ i, A i) ↪ ℕ)

def finite_product : Prop :=
  ∀ (I : Type u) (A : I → Type v), Finite I →
    (∀ i, Nonempty (A i ↪ ℕ)) → Nonempty (((i : I) → A i) ↪ ℕ)

def integer_countable : Prop :=
  Nonempty (IntegerPairs.Z ↪ ℕ)

def rational_countable : Prop :=
  Nonempty (C05_03.Q ↪ ℕ)

end Specs.JointFoundations.FND01.C03_02
