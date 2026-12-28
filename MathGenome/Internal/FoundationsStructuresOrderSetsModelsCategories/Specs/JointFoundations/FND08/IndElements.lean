import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Elements
import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits

open CategoryTheory Limits Opposite
namespace Specs.JointFoundations.FND08
universe w

def liftElementsDiagramType : Prop :=
  ∀ {A I : Type w} [SmallCategory A] [SmallCategory I]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {D : I ⥤ Aᵒᵖ ⥤ Type w} (c : Cocone D), IsColimit c →
    ∀ {J : Type w} [SmallCategory J] (F : J ⥤ Elements c.pt),
    HasCardinalLT (Arrow J) κ →
    ∃ (i : I) (x : ∀ j, (D.obj i).obj (F.obj j).unop.obj),
      (∀ j, (c.ι.app i).app _ (x j) = (F.obj j).unop.val) ∧
      ∀ {j k} (f : j ⟶ k), (D.obj i).map (F.map f).unop.hom (x k) = x j

def elementsFilteredColimitType : Prop :=
  ∀ {A I : Type w} [SmallCategory A] [SmallCategory I]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {D : I ⥤ Aᵒᵖ ⥤ Type w} (c : Cocone D), IsColimit c →
    (∀ i, IsCardinalFiltered (Elements (D.obj i)) κ) →
    IsCardinalFiltered (Elements c.pt) κ

def isCardinalInd_iffType : Prop :=
  ∀ {A : Type w} [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (P : Aᵒᵖ ⥤ Type w), IsCardinalInd A κ P ↔ IsCardinalFiltered (Elements P) κ

def cardinalIndClosedType : Prop :=
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    (IsCardinalInd A κ).IsClosedUnderCardinalFilteredColimits κ

end Specs.JointFoundations.FND08
