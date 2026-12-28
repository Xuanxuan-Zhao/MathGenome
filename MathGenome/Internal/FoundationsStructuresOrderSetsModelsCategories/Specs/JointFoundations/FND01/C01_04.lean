import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic

namespace JointFoundations.FND01.Relations

open Relation
universe u v w t

/-- Transport a binary relation by taking inverse images of both points. -/
def transport {X : Type u} {Y : Type v} (e : X ≃ Y) (R : X → X → Prop) (a b : Y) : Prop :=
  R (e.symm a) (e.symm b)

namespace Specs

def comp_assoc : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w} {W : Type t}
    (R : X → Y → Prop) (S : Y → Z → Prop) (T : Z → W → Prop),
    Comp (Comp R S) T = Comp R (Comp S T)

def diagonal : Prop :=
  ∀ {X : Type u} {Y : Type v} (R : X → Y → Prop), Comp Eq R = R ∧ Comp R Eq = R

def opposite_comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w} (R : X → Y → Prop) (S : Y → Z → Prop),
    flip (Comp R S) = Comp (flip S) (flip R)

def transport_opposite : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y) (R : X → X → Prop),
    transport e (flip R) = flip (transport e R)

def transport_comp : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y) (R S : X → X → Prop),
    transport e (Comp R S) = Comp (transport e R) (transport e S)

def transport_diagonal : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y), transport e Eq = Eq

def transport_reflexive : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y) (R : X → X → Prop),
    (∀ a, transport e R a a) ↔ (∀ x, R x x)

def transport_symmetric : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y) (R : X → X → Prop),
    (∀ a b, transport e R a b → transport e R b a) ↔ (∀ x y, R x y → R y x)

def transport_transitive : Prop :=
  ∀ {X : Type u} {Y : Type v} (e : X ≃ Y) (R : X → X → Prop),
    (∀ a b c, transport e R a b → transport e R b c → transport e R a c) ↔
    (∀ x y z, R x y → R y z → R x z)

end Specs
end JointFoundations.FND01.Relations
