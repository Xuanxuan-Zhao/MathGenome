import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C01_04

namespace JointFoundations.FND01.Relations

open Relation
universe u v w t
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type t}

theorem comp_assoc (R : X → Y → Prop) (S : Y → Z → Prop) (T : Z → W → Prop) :
    Comp (Comp R S) T = Comp R (Comp S T) :=
  Relation.comp_assoc

theorem diagonal (R : X → Y → Prop) : Comp Eq R = R ∧ Comp R Eq = R :=
  ⟨Relation.eq_comp, Relation.comp_eq⟩

theorem opposite_comp (R : X → Y → Prop) (S : Y → Z → Prop) :
    flip (Comp R S) = Comp (flip S) (flip R) :=
  Relation.flip_comp

variable (e : X ≃ Y)

theorem transport_opposite (R : X → X → Prop) :
    transport e (flip R) = flip (transport e R) := rfl

theorem transport_comp (R S : X → X → Prop) :
    transport e (Comp R S) = Comp (transport e R) (transport e S) := by
  funext a b
  exact propext (e.exists_congr_left (p := fun x => R (e.symm a) x ∧ S x (e.symm b)))

theorem transport_diagonal : transport e Eq = Eq := by
  funext a b
  exact propext e.symm.injective.eq_iff

theorem transport_reflexive (R : X → X → Prop) :
    (∀ a, transport e R a a) ↔ (∀ x, R x x) :=
  e.symm.forall_congr_right (q := fun x => R x x)

theorem transport_symmetric (R : X → X → Prop) :
    (∀ a b, transport e R a b → transport e R b a) ↔ (∀ x y, R x y → R y x) :=
  Equiv.forall₂_congr e.symm e.symm (by intros; rfl)

theorem transport_transitive (R : X → X → Prop) :
    (∀ a b c, transport e R a b → transport e R b c → transport e R a c) ↔
    (∀ x y z, R x y → R y z → R x z) :=
  Equiv.forall₃_congr e.symm e.symm e.symm (by intros; rfl)

end JointFoundations.FND01.Relations
