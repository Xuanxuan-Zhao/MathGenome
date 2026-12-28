import Mathlib.Data.Set.Lattice.Image

namespace Specs.JointFoundations.FND01.C01_01

universe u v w

def set_ext_iff : Prop :=
  ∀ {X : Type u} (A C : Set X), A = C ↔ ∀ x, x ∈ A ↔ x ∈ C

def image_subset_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (A : Set X) (B : Set Y),
    f '' A ⊆ B ↔ A ⊆ f ⁻¹' B

def preimage_iUnion : Prop :=
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (B : J → Set Y),
    f ⁻¹' (⋃ j, B j) = ⋃ j, f ⁻¹' B j

def preimage_iInter : Prop :=
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (B : J → Set Y),
    f ⁻¹' (⋂ j, B j) = ⋂ j, f ⁻¹' B j

def preimage_compl : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y),
    f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ

def image_iUnion : Prop :=
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (A : J → Set X),
    f '' (⋃ j, A j) = ⋃ j, f '' A j

def image_inter_subset : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (A C : Set X),
    f '' (A ∩ C) ⊆ f '' A ∩ f '' C

def image_inter_iff_injective : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y),
    (∀ A C : Set X, f '' (A ∩ C) = f '' A ∩ f '' C) ↔ Function.Injective f

end Specs.JointFoundations.FND01.C01_01
