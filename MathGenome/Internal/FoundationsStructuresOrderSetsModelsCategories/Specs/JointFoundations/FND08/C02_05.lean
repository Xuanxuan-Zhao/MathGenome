import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Elements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointwise

open CategoryTheory CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08

universe w v u

/-- The specific legs of the colimit cocone are the inverse Yoneda images. -/
def presheafDensity : Prop :=
  ∀ {C : Type u} [Category.{v} C] [LocallySmall.{w} C] (P : Presheaves.{w} C),
    ∃ ι : elementsProjection P ⋙ shrinkYoneda.{w} ⟶ (Functor.const (Elements P)).obj P,
      (∀ (A : C) (x : P.obj (op A)), ι.app (element P A x) = shrinkYonedaEquiv.symm x) ∧
      Nonempty (IsColimit (Cocone.mk P ι))

/-- An isomorphism of categories specified by bijections on objects and hom sets,
with the underlying objects and arrows fixed by the projection. -/
def elementsOfRepresentable : Prop :=
  ∀ {C : Type u} [Category.{v} C] [LocallySmall.{w} C] (B : C),
    let P := shrinkYoneda.{w}.obj B
    ∃ F : Elements P ⥤ Over B, Function.Bijective F.obj ∧ F.Full ∧ F.Faithful ∧
      F ⋙ Over.forget B = elementsProjection P ∧
      ∀ (A : C) (f : A ⟶ B),
        F.obj (element P A (shrinkYonedaObjObjEquiv.symm f)) = Over.mk f

end Specs.JointFoundations.FND08
