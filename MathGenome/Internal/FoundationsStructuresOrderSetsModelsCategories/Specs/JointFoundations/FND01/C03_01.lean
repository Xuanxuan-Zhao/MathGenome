import Mathlib.Data.Fintype.Card

namespace Specs.JointFoundations.FND01.C03_01

universe u v

def uniqueSize : Prop :=
  ∀ (A : Type u), (∃ m : ℕ, Nonempty (A ≃ Fin m)) →
    ∃! m : ℕ, Nonempty (A ≃ Fin m)

def finiteCardinality : Prop :=
  ∀ (A : Type u) (B : Type v) (m n : ℕ),
    Nonempty (A ≃ Fin m) → Nonempty (B ≃ Fin n) →
    (∀ f : A → B, Function.Injective f → m ≤ n) ∧
    (∀ f : A → B, Function.Surjective f → n ≤ m) ∧
    (m = n → ∀ f : A → B, Function.Injective f ↔ Function.Surjective f) ∧
    Nonempty ((A ⊕ B) ≃ Fin (m + n)) ∧
    Nonempty ((A × B) ≃ Fin (m * n))

end Specs.JointFoundations.FND01.C03_01
