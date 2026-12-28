import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03
import Mathlib.CategoryTheory.ShrinkYoneda

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08

universe w v u

-- The hom sets are transported into the set universe w by the indicated equivalences.

def presheafYoneda : Prop :=
  ∀ (C : Type u) [Category.{v} C] [LocallySmall.{w} C],
    let H := shrinkYoneda.{w} (C := C)
    H.Full ∧ H.Faithful ∧
    ∀ (P : Cᵒᵖ ⥤ Type w) (A : C),
      let E : (H.obj A ⟶ P) ≃ P.obj (op A) := shrinkYonedaEquiv
      (∀ α, E α = α.app (op A) (shrinkYonedaObjObjEquiv.symm (𝟙 A))) ∧
      (∀ (x : P.obj (op A)) (B : C) (f : B ⟶ A),
        (E.symm x).app (op B) (shrinkYonedaObjObjEquiv.symm f) = P.map f.op x) ∧
      (∀ (α : H.obj A ⟶ P) (B : C) (f : B ⟶ A),
        P.map f.op (E α) = shrinkYonedaEquiv (H.map f ≫ α)) ∧
      (∀ (α : H.obj A ⟶ P) (Q : Cᵒᵖ ⥤ Type w) (β : P ⟶ Q),
        shrinkYonedaEquiv (α ≫ β) = β.app (op A) (E α)) ∧
      (∃ e : (H.obj A ≅ P) ≃
          {x : P.obj (op A) // ∀ B : Cᵒᵖ, Function.Bijective ((E.symm x).app B)},
        ∀ i, (e i).val = E i.hom) ∧
      (∀ (B : C) (i : H.obj A ≅ P) (j : H.obj B ≅ P),
        ∃! k : A ≅ B, H.map k.hom ≫ j.hom = i.hom)

def covariantYoneda : Prop :=
  ∀ (C : Type u) [Category.{v} C] [LocallySmall.{w} C],
    let H := shrinkCoyoneda.{w} (C := C)
    H.Full ∧ H.Faithful ∧
    ∀ (P : C ⥤ Type w) (A : Cᵒᵖ),
      let E : (H.obj A ⟶ P) ≃ P.obj A.unop := shrinkCoyonedaEquiv
      (∀ α, E α = α.app A.unop (shrinkCoyonedaObjObjEquiv.symm (𝟙 A.unop))) ∧
      (∀ (x : P.obj A.unop) (B : Cᵒᵖ) (f : B ⟶ A),
        (E.symm x).app B.unop (shrinkCoyonedaObjObjEquiv.symm f.unop) = P.map f.unop x) ∧
      (∀ (α : H.obj A ⟶ P) (B : Cᵒᵖ) (f : B ⟶ A),
        P.map f.unop (E α) = shrinkCoyonedaEquiv (H.map f ≫ α)) ∧
      (∀ (α : H.obj A ⟶ P) (Q : C ⥤ Type w) (β : P ⟶ Q),
        shrinkCoyonedaEquiv (α ≫ β) = β.app A.unop (E α)) ∧
      (∃ e : (H.obj A ≅ P) ≃
          {x : P.obj A.unop // ∀ B : C, Function.Bijective ((E.symm x).app B)},
        ∀ i, (e i).val = E i.hom) ∧
      (∀ (B : Cᵒᵖ) (i : H.obj A ≅ P) (j : H.obj B ≅ P),
        ∃! k : A ≅ B, H.map k.hom ≫ j.hom = i.hom)

end Specs.JointFoundations.FND08
