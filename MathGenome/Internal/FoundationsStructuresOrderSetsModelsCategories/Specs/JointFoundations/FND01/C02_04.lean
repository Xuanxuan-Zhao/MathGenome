import Mathlib.Logic.Equiv.Defs

namespace Specs.JointFoundations.FND01.C02_04

universe u v w

def comparison_iff : Prop :=
  ∀ {X : Type u} {Q : Type v} {P : Type w} (q : X → Q) (r : X → P),
    Function.Surjective q → Function.Surjective r →
    ((∃ e : Q ≃ P, e ∘ q = r) ↔ ∀ x y : X, q x = q y ↔ r x = r y)

def comparison_unique : Prop :=
  ∀ {X : Type u} {Q : Type v} {P : Type w} (q : X → Q) (r : X → P),
    Function.Surjective q → ∀ e f : Q ≃ P, e ∘ q = r → f ∘ q = r → e = f

end Specs.JointFoundations.FND01.C02_04
