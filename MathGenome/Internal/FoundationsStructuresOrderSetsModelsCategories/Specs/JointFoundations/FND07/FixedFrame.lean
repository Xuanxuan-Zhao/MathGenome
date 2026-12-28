import Mathlib.Order.Nucleus

universe u

namespace JointFoundations.FND07.Specs

def nucleusCharacterization : Prop :=
  ∀ {L : Type u} [Order.Frame L] (f : L → L),
    (∃ j : Nucleus L, ⇑j = f) ↔
      Monotone f ∧ (∀ x, x ≤ f x) ∧ (∀ x, f (f x) = f x) ∧
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ f ⊤ = ⊤

def nucleusFixed : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j : Nucleus L) (x : L),
    x ∈ Set.range j ↔ j x = x

def fixedFrameInf : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j : Nucleus L) (S : Set (Set.range j)),
    (sInf S).val = sInf (Subtype.val '' S)

def fixedFrameSup : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j : Nucleus L) (S : Set (Set.range j)),
    (sSup S).val = j (sSup (Subtype.val '' S))

def nucleusProjection : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j : Nucleus L),
    Function.Surjective (j.restrict : FrameHom L (Set.range j)) ∧
    ∀ x, (j.restrict x).val = j x

def nucleusOrder : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j k : Nucleus L),
    (j ≤ k ↔ Set.range k ⊆ Set.range j) ∧
    (j ≤ k ↔ k ∘ j = ⇑k)

def nucleusFactor : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j k : Nucleus L), j ≤ k →
    ∃ p : FrameHom (Set.range j) (Set.range k),
      (∀ x, p x = k.restrict x.val) ∧ p.comp j.restrict = k.restrict ∧
      Function.Surjective p

end JointFoundations.FND07.Specs
