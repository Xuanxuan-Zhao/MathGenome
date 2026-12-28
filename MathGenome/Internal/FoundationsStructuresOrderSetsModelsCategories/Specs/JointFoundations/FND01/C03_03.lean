import Mathlib.Data.Set.Insert
import Mathlib.Basic.Countable.Defs

namespace Specs.JointFoundations.FND01.C03_03

universe u

def noSurjection : Prop :=
  ∀ (A : Type u) (f : A → Set A), ¬ Function.Surjective f

def singletonInjection : Prop :=
  ∀ A : Type u, Function.Injective (fun a : A => ({a} : Set A))

def noReverseInjection : Prop :=
  ∀ (A : Type u) (g : Set A → A), ¬ Function.Injective g

def characteristicEquiv : Prop :=
  ∃ e : Set ℕ ≃ (ℕ → Fin 2),
    (∀ S n, e S n = 1 ↔ n ∈ S) ∧
    (∀ b, e.symm b = {n | b n = 1})

def binaryUncountable : Prop := Uncountable (ℕ → Fin 2)

end Specs.JointFoundations.FND01.C03_03
