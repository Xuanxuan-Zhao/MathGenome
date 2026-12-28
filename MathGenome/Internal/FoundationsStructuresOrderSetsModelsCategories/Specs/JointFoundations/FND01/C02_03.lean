import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.ExistsUnique

namespace Specs.JointFoundations.FND01.C02_03

universe u v

def imageEquiv_mk : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (x : X),
    (Setoid.quotientKerEquivRange f (Quotient.mk (Setoid.ker f) x)).val = f x

def unique_imageEquiv : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y),
    ∃! b : Quotient (Setoid.ker f) ≃ Set.range f,
      ∀ x : X, (b (Quotient.mk (Setoid.ker f) x)).val = f x

def image_factorization : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y),
    (Subtype.val : Set.range f → Y) ∘ Setoid.quotientKerEquivRange f ∘
      Quotient.mk (Setoid.ker f) = f

end Specs.JointFoundations.FND01.C02_03
