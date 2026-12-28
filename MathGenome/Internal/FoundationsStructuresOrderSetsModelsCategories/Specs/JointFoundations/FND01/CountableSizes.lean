import Mathlib.Basic.Finite.Defs

namespace Specs.JointFoundations.FND01

universe u v

def countableSizes : Prop :=
  ∀ X : Type u, (∃ f : X → ℕ, Function.Injective f) →
    (∃ n : ℕ, Nonempty (X ≃ Fin n)) ∨ Nonempty (X ≃ ℕ)

def countableSequence : Prop :=
  ∀ X : Type u, Nonempty X →
    ((∃ f : X → ℕ, Function.Injective f) ↔ ∃ s : ℕ → X, Function.Surjective s)

def countableFiniteProduct : Prop :=
  ∀ (I : Type u) (A : I → Type v), Finite I →
    (∀ i, ∃ f : A i → ℕ, Function.Injective f) →
    ∃ code : ((i : I) → A i) → ℕ, Function.Injective code

end Specs.JointFoundations.FND01
