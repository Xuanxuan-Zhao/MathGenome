import Mathlib.Data.Set.Lattice.Image

namespace Specs.JointFoundations.FND01.C02_05

universe u v

def Saturated {X : Type u} (s : Setoid X) (A : Set X) : Prop :=
  ∀ ⦃a x : X⦄, a ∈ A → s.r x a → x ∈ A

def saturation_eq : Prop :=
  ∀ {X : Type u} (s : Setoid X) (A : Set X),
    Quotient.mk s ⁻¹' (Quotient.mk s '' A) = {x | ∃ a ∈ A, s.r x a}

def saturated_preimage : Prop :=
  ∀ {X : Type u} (s : Setoid X) (B : Set (Quotient s)),
    Saturated s (Quotient.mk s ⁻¹' B)

def least_saturation : Prop :=
  ∀ {X : Type u} (s : Setoid X) (A : Set X),
    Saturated s (Quotient.mk s ⁻¹' (Quotient.mk s '' A)) ∧
    A ⊆ Quotient.mk s ⁻¹' (Quotient.mk s '' A) ∧
    ∀ S : Set X, Saturated s S → A ⊆ S → Quotient.mk s ⁻¹' (Quotient.mk s '' A) ⊆ S

def saturated_iff_union_classes : Prop :=
  ∀ {X : Type u} (s : Setoid X) (A : Set X),
    Saturated s A ↔ ∃ T : Set X, A = ⋃ a ∈ T, {x | s.r x a}

def preimage_image : Prop :=
  ∀ {X : Type u} (s : Setoid X) (A : Set X) (_h : Saturated s A),
    Quotient.mk s ⁻¹' (Quotient.mk s '' A) = A

def image_preimage : Prop :=
  ∀ {X : Type u} (s : Setoid X) (B : Set (Quotient s)),
    Quotient.mk s '' (Quotient.mk s ⁻¹' B) = B

def subset_correspondence : Prop :=
  ∀ {X : Type u} (s : Setoid X),
    ∃ e : Set (Quotient s) ≃ {A : Set X // Saturated s A},
      (∀ B, (e B).val = Quotient.mk s ⁻¹' B) ∧
      (∀ A, e.symm A = Quotient.mk s '' A.val) ∧
      (∀ B C, B ⊆ C → (e B).val ⊆ (e C).val) ∧
      (∀ A D : {A : Set X // Saturated s A}, A.val ⊆ D.val → e.symm A ⊆ e.symm D)

def preimage_iUnion : Prop :=
  ∀ {X : Type u} (s : Setoid X) {J : Type v} (B : J → Set (Quotient s)),
    Quotient.mk s ⁻¹' (⋃ i, B i) = (⋃ i, Quotient.mk s ⁻¹' B i)

def saturated_iUnion : Prop :=
  ∀ {X : Type u} (s : Setoid X) {J : Type v} (A : J → Set X) (_h : ∀ i, Saturated s (A i)),
    Saturated s (⋃ i, A i) ∧
    Quotient.mk s '' (⋃ i, A i) = (⋃ i, Quotient.mk s '' A i)

def preimage_iInter : Prop :=
  ∀ {X : Type u} (s : Setoid X) {J : Type v} (B : J → Set (Quotient s)),
    Quotient.mk s ⁻¹' (⋂ i, B i) = (⋂ i, Quotient.mk s ⁻¹' B i)

def saturated_iInter : Prop :=
  ∀ {X : Type u} (s : Setoid X) {J : Type v} (A : J → Set X) (_h : ∀ i, Saturated s (A i)),
    Saturated s (⋂ i, A i) ∧
    Quotient.mk s '' (⋂ i, A i) = (⋂ i, Quotient.mk s '' A i)

def preimage_compl : Prop :=
  ∀ {X : Type u} (s : Setoid X) (B : Set (Quotient s)),
    Quotient.mk s ⁻¹' (B)ᶜ = (Quotient.mk s ⁻¹' B)ᶜ

def saturated_compl : Prop :=
  ∀ {X : Type u} (s : Setoid X) (A : Set X) (_h : Saturated s A),
    Saturated s (A)ᶜ ∧
    Quotient.mk s '' (A)ᶜ = (Quotient.mk s '' A)ᶜ

end Specs.JointFoundations.FND01.C02_05
