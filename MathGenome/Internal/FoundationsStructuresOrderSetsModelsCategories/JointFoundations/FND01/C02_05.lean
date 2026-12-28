import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_02

namespace JointFoundations.FND01.C02_05

open Specs.JointFoundations.FND01.C02_05 (Saturated)
open C02_02

universe u v
variable {X : Type u} (s : Setoid X)

theorem saturation_eq (A : Set X) :
    Quotient.mk s ⁻¹' (Quotient.mk s '' A) = {x | ∃ a ∈ A, s.r x a} := by
  ext x
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, (projection_eq_iff s x a).mp e.symm⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, ((projection_eq_iff s x a).mpr h).symm⟩

theorem saturated_preimage (B : Set (Quotient s)) :
    Saturated s (Quotient.mk s ⁻¹' B) := by
  intro a x ha h
  change Quotient.mk s x ∈ B
  rw [(projection_eq_iff s x a).mpr h]
  exact ha

theorem least_saturation (A : Set X) :
    Saturated s (Quotient.mk s ⁻¹' (Quotient.mk s '' A)) ∧
    A ⊆ Quotient.mk s ⁻¹' (Quotient.mk s '' A) ∧
    ∀ S : Set X, Saturated s S → A ⊆ S → Quotient.mk s ⁻¹' (Quotient.mk s '' A) ⊆ S := by
  refine ⟨saturated_preimage s _, fun a ha => ⟨a, ha, rfl⟩, ?_⟩
  intro S hS hAS
  rw [saturation_eq]
  rintro x ⟨a, ha, h⟩
  exact hS (hAS ha) h

theorem saturated_iff_union_classes (A : Set X) :
    Saturated s A ↔ ∃ T : Set X, A = ⋃ a ∈ T, {x | s.r x a} := by
  constructor
  · intro h
    refine ⟨A, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨x, hx, s.iseqv.refl x⟩, fun ⟨_, ha, e⟩ => h ha e⟩
  · rintro ⟨T, rfl⟩
    have e : (⋃ a ∈ T, {x | s.r x a}) = Quotient.mk s ⁻¹' (Quotient.mk s '' T) := by
      rw [saturation_eq]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    rw [e]
    exact saturated_preimage s _

theorem preimage_image (A : Set X) (h : Saturated s A) :
    Quotient.mk s ⁻¹' (Quotient.mk s '' A) = A := by
  obtain ⟨_, h₁, h₂⟩ := least_saturation s A
  exact Set.Subset.antisymm (h₂ A h (fun _ hx => hx)) h₁

theorem image_preimage (B : Set (Quotient s)) :
    Quotient.mk s '' (Quotient.mk s ⁻¹' B) = B := by
  exact Set.image_preimage_eq B (projection_surjective s)

theorem subset_correspondence :
    ∃ e : Set (Quotient s) ≃ {A : Set X // Saturated s A},
      (∀ B, (e B).val = Quotient.mk s ⁻¹' B) ∧
      (∀ A, e.symm A = Quotient.mk s '' A.val) ∧
      (∀ B C, B ⊆ C → (e B).val ⊆ (e C).val) ∧
      (∀ A D : {A : Set X // Saturated s A}, A.val ⊆ D.val → e.symm A ⊆ e.symm D) := by
  refine ⟨{
    toFun := fun B => ⟨Quotient.mk s ⁻¹' B, saturated_preimage s B⟩
    invFun := fun A => Quotient.mk s '' A.val
    left_inv := image_preimage s
    right_inv := fun A => Subtype.ext (preimage_image s A.val A.property)
  }, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · exact fun _ _ h => Set.preimage_mono h
  · exact fun _ _ h => Set.image_mono h

theorem preimage_iUnion {J : Type v} (B : J → Set (Quotient s)) :
    Quotient.mk s ⁻¹' (⋃ i, B i) = (⋃ i, Quotient.mk s ⁻¹' B i) := by
  exact C01_01.preimage_iUnion _ _

theorem saturated_iUnion {J : Type v} (A : J → Set X) (h : ∀ i, Saturated s (A i)) :
    Saturated s (⋃ i, A i) ∧
    Quotient.mk s '' (⋃ i, A i) = (⋃ i, Quotient.mk s '' A i) := by
  have e := preimage_iUnion s (fun i => Quotient.mk s '' A i)
  simp only [fun i => preimage_image s _ (h i)] at e
  rw [← e]
  exact ⟨saturated_preimage s _, image_preimage s _⟩

theorem preimage_iInter {J : Type v} (B : J → Set (Quotient s)) :
    Quotient.mk s ⁻¹' (⋂ i, B i) = (⋂ i, Quotient.mk s ⁻¹' B i) := by
  exact C01_01.preimage_iInter _ _

theorem saturated_iInter {J : Type v} (A : J → Set X) (h : ∀ i, Saturated s (A i)) :
    Saturated s (⋂ i, A i) ∧
    Quotient.mk s '' (⋂ i, A i) = (⋂ i, Quotient.mk s '' A i) := by
  have e := preimage_iInter s (fun i => Quotient.mk s '' A i)
  simp only [fun i => preimage_image s _ (h i)] at e
  rw [← e]
  exact ⟨saturated_preimage s _, image_preimage s _⟩

theorem preimage_compl (B : Set (Quotient s)) :
    Quotient.mk s ⁻¹' (B)ᶜ = (Quotient.mk s ⁻¹' B)ᶜ := by
  exact C01_01.preimage_compl _ _

theorem saturated_compl (A : Set X) (h : Saturated s A) :
    Saturated s (A)ᶜ ∧
    Quotient.mk s '' (A)ᶜ = (Quotient.mk s '' A)ᶜ := by
  have e := preimage_compl s (Quotient.mk s '' A)
  simp only [preimage_image s _ h] at e
  rw [← e]
  exact ⟨saturated_preimage s _, image_preimage s _⟩

end JointFoundations.FND01.C02_05
