import Mathlib.Order.GaloisConnection.Defs

namespace Specs.JointFoundations.FND07.C03_01

universe v w

def adjunction_iff : Prop :=
  ∀ {P : Type v} {Q : Type w} [Preorder P] [Preorder Q]
    (l : P → Q) (u : Q → P),
    GaloisConnection l u ↔
      Monotone l ∧ Monotone u ∧ (∀ x, x ≤ u (l x)) ∧ (∀ y, l (u y) ≤ y)

def upperAdjoint_unique : Prop :=
  ∀ {P : Type v} {Q : Type w} [PartialOrder P] [Preorder Q]
    {l : P → Q} {u u' : Q → P}
    (_h : GaloisConnection l u) (_h' : GaloisConnection l u'),
    u = u'

def lowerAdjoint_unique : Prop :=
  ∀ {P : Type v} {Q : Type w} [Preorder P] [PartialOrder Q]
    {l l' : P → Q} {u : Q → P}
    (_h : GaloisConnection l u) (_h' : GaloisConnection l' u),
    l = l'

def adjunction_composites : Prop :=
  ∀ {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {l : P → Q} {u : Q → P} (_h : GaloisConnection l u),
    (Monotone (u ∘ l) ∧ (∀ x, x ≤ u (l x)) ∧ (∀ x, u (l (u (l x))) = u (l x))) ∧
    (Monotone (l ∘ u) ∧ (∀ y, l (u y) ≤ y) ∧ (∀ y, l (u (l (u y))) = l (u y)))

end Specs.JointFoundations.FND07.C03_01
