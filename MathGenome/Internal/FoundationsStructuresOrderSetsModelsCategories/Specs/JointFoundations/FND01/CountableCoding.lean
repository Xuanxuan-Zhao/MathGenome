import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Embedding.Basic

namespace Specs.JointFoundations.FND01.CountableCoding

universe u v

def sigmaCoding : Prop :=
  ∀ {I : Type u} {A : I → Type v} (e : I ↪ ℕ) (f : ∀ i, A i ↪ ℕ),
    ∃ c : (Σ i, A i) ↪ ℕ, ∀ i a, c ⟨i, a⟩ = Nat.pair (e i) (f i a)

def unionCoding : Prop :=
  ∀ {I : Type u} {X : Type v} (A : I → Set X) (e : I ↪ ℕ) (f : ∀ i, ↥(A i) ↪ ℕ),
    ∃ c : ↥(⋃ i, A i) ↪ ℕ, ∀ x,
      (∃ i, ∃ h : x.val ∈ A i, Nat.pair (e i) (f i ⟨x.val, h⟩) = c x) ∧
      (∀ i (h : x.val ∈ A i), c x ≤ Nat.pair (e i) (f i ⟨x.val, h⟩))

def sigmaCountable : Prop :=
  ∀ {I : Type u} {A : I → Type v}, Nonempty (I ↪ ℕ) →
    (∀ i, Nonempty (A i ↪ ℕ)) → Nonempty ((Σ i, A i) ↪ ℕ)

def unionCountable : Prop :=
  ∀ {I : Type u} {X : Type v} (A : I → Set X), Nonempty (I ↪ ℕ) →
    (∀ i, Nonempty (↥(A i) ↪ ℕ)) → Nonempty (↥(⋃ i, A i) ↪ ℕ)

end Specs.JointFoundations.FND01.CountableCoding
