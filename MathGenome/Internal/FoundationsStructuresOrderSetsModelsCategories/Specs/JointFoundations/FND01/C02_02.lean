import Mathlib.Basic.ExistsUnique
import Mathlib.Logic.Function.Defs

namespace Specs.JointFoundations.FND01.C02_02

universe u v

def projection_surjective : Prop :=
  ∀ {X : Type u} (s : Setoid X), Function.Surjective (Quotient.mk s)

def projection_eq_iff : Prop :=
  ∀ {X : Type u} (s : Setoid X) (x y : X),
    Quotient.mk s x = Quotient.mk s y ↔ s.r x y

def unique_factor_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} (s : Setoid X) (f : X → Y),
    (∃! g : Quotient s → Y, g ∘ Quotient.mk s = f) ↔
      ∀ x y : X, s.r x y → f x = f y

def precomp_bijective : Prop :=
  ∀ {X : Type u} (s : Setoid X) (Y : Type v),
    Function.Bijective (fun g : Quotient s → Y =>
      (⟨g ∘ Quotient.mk s, fun _ _ h => congrArg g (Quotient.sound h)⟩ :
        {f : X → Y // ∀ x y : X, s.r x y → f x = f y}))

end Specs.JointFoundations.FND01.C02_02
