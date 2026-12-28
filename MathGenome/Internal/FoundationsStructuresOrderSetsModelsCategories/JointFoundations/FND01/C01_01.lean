import Mathlib.Data.Set.Lattice.Image

namespace JointFoundations.FND01.C01_01

universe u v w

theorem set_ext_iff :
  ∀ {X : Type u} (A C : Set X), A = C ↔ ∀ x, x ∈ A ↔ x ∈ C :=
  fun _ _ => Set.ext_iff

theorem image_subset_iff :
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (A : Set X) (B : Set Y),
    f '' A ⊆ B ↔ A ⊆ f ⁻¹' B :=
  fun _ _ _ => Set.image_subset_iff

theorem preimage_iUnion :
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (B : J → Set Y),
    f ⁻¹' (⋃ j, B j) = ⋃ j, f ⁻¹' B j :=
  fun _ _ => Set.preimage_iUnion

theorem preimage_iInter :
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (B : J → Set Y),
    f ⁻¹' (⋂ j, B j) = ⋂ j, f ⁻¹' B j :=
  fun _ _ => Set.preimage_iInter

theorem preimage_compl :
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y),
    f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ :=
  fun _ _ => Set.preimage_compl

theorem image_iUnion :
  ∀ {X : Type u} {Y : Type v} {J : Type w} (f : X → Y) (A : J → Set X),
    f '' (⋃ j, A j) = ⋃ j, f '' A j :=
  fun _ _ => Set.image_iUnion

theorem image_inter_subset :
  ∀ {X : Type u} {Y : Type v} (f : X → Y) (A C : Set X),
    f '' (A ∩ C) ⊆ f '' A ∩ f '' C :=
  Set.image_inter_subset

theorem image_inter_iff_injective :
  ∀ {X : Type u} {Y : Type v} (f : X → Y),
    (∀ A C : Set X, f '' (A ∩ C) = f '' A ∩ f '' C) ↔ Function.Injective f := by
  intro X Y f
  constructor
  · intro preserve x y hxy
    have hm : f x ∈ f '' ({x} ∩ {y} : Set X) := by
      rw [preserve]
      exact ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    obtain ⟨z, hz, _⟩ := hm
    have hx : z = x := hz.1
    have hy : z = y := hz.2
    exact hx.symm.trans hy
  · exact fun hf _ _ => Set.image_inter hf

end JointFoundations.FND01.C01_01
