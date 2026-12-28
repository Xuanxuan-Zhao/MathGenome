import Mathlib.Order.Setoid.Partition

namespace Specs.JointFoundations.FND01.C02_01

universe u

def partition_iff_cover : Prop :=
  ∀ {X : Type u} (P : Set (Set X)),
      Setoid.IsPartition P ↔
        (∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

def empty_partition_iff : Prop :=
  ∀ {X : Type u} [IsEmpty X] (P : Set (Set X)),
      Setoid.IsPartition P ↔ P = ∅

def classes_partition : Prop :=
  ∀ {X : Type u} (r : Setoid X), Setoid.IsPartition r.classes

def same_block : Prop :=
  ∀ {X : Type u} (P : Set (Set X)) (h : Setoid.IsPartition P) (x y : X),
      Setoid.mkClasses P h.2 x y ↔ ∃ B ∈ P, x ∈ B ∧ y ∈ B

def recover_relation : Prop :=
  ∀ {X : Type u} (r : Setoid X),
      Setoid.mkClasses r.classes r.isPartition_classes.2 = r

def recover_partition : Prop :=
  ∀ {X : Type u} (P : Set (Set X)) (h : Setoid.IsPartition P),
      (Setoid.mkClasses P h.2).classes = P

def class_eq_iff : Prop :=
  ∀ {X : Type u} (r : Setoid X) (x y : X),
      {u | r u x} = {u | r u y} ↔ r x y

def quotient_projection : Prop :=
  ∀ {X : Type u} (r : Setoid X),
      (∀ x, (r.quotientEquivClasses (Quotient.mk r x) : Set X) = {u | r u x}) ∧
      Function.Surjective (Quotient.mk r) ∧
      (∀ x y, Quotient.mk r x = Quotient.mk r y ↔ r x y)

end Specs.JointFoundations.FND01.C02_01
