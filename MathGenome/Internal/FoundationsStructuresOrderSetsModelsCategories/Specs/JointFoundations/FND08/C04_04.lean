import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Monoidal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_03
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace Specs.JointFoundations.FND08.ModuleTensor
open FreeObjects
universe u

def constraints : Prop :=
  ∀ (R : Type u) [CommRing R],
  Nonempty (MonoidalStructure (ModuleCat.{u} R)) ∧
  Nonempty (SymmetricStructure (ModuleCat.{u} R)) ∧
  TensorUnit (ModuleCat.{u} R) = ModuleCat.of R R ∧
  ∀ (A B C D : ModuleCat.{u} R),
    A ⊗ B = ModuleCat.of R (TensorProduct R A B) ∧
    (∀ (f : A ⟶ C) (g : B ⟶ D) (a : A) (b : B),
      (f ⊗ₘ g) (a ⊗ₜ[R] b) = f a ⊗ₜ[R] g b) ∧
    (∀ (a : A) (b : B) (c : C),
      (α_ A B C).hom ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a ⊗ₜ[R] (b ⊗ₜ[R] c)) ∧
    (∀ (r : R) (a : A), (λ_ A).hom (r ⊗ₜ[R] a) = r • a) ∧
    (∀ (r : R) (a : A), (ρ_ A).hom (a ⊗ₜ[R] r) = r • a) ∧
    (∀ a : A, (λ_ A).inv a = (1 : R) ⊗ₜ[R] a) ∧
    (∀ a : A, (ρ_ A).inv a = a ⊗ₜ[R] (1 : R)) ∧
    (∀ (a : A) (b : B), (β_ A B).hom (a ⊗ₜ[R] b) = b ⊗ₜ[R] a)

def coherence : Prop :=
  ∀ (R : Type u) [CommRing R] (A B C D : ModuleCat.{u} R),
    ((α_ A B C).hom ▷ D ≫ (α_ A (B ⊗ C) D).hom ≫ A ◁ (α_ B C D).hom =
      (α_ (A ⊗ B) C D).hom ≫ (α_ A B (C ⊗ D)).hom) ∧
    ((α_ A (𝟙_ _) B).hom ≫ A ◁ (λ_ B).hom = (ρ_ A).hom ▷ B) ∧
    ((β_ A (B ⊗ C)).hom =
      (α_ A B C).inv ≫ (β_ A B).hom ▷ C ≫ (α_ B A C).hom ≫
        B ◁ (β_ A C).hom ≫ (α_ B C A).inv) ∧
    ((β_ (A ⊗ B) C).hom =
      (α_ A B C).hom ≫ A ◁ (β_ B C).hom ≫ (α_ A C B).inv ≫
        (β_ A C).hom ▷ B ≫ (α_ C A B).hom) ∧
    ((β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B))

def closedTensor : Prop :=
  ∀ (R : Type u) [CommRing R],
    Nonempty (ClosedStructure (ModuleCat.{u} R)) ∧
    ∀ B : ModuleCat.{u} R, tensorRight B = tensorWith R B ∧
      ∃ (i : ihom B ≅ homFrom R B) (d : tensorWith R B ⊣ homFrom R B),
        ∀ (A C : ModuleCat.{u} R) (h : A ⊗ B ⟶ C),
          (RightTensorHomEquiv A B C h ≫ i.hom.app C = d.homEquiv A C h) ∧
          ∀ (x : A) (y : B),
            let t : B →ₗ[R] C := d.homEquiv A C h x
            t y = h (x ⊗ₜ[R] y)

end Specs.JointFoundations.FND08.ModuleTensor
