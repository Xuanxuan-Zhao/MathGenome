import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Filtered
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-! FND08 D02. Small sets live in Type w. The categories may have large
object types. As in Mathlib, the Hom preservation predicate can be used
even before assuming existence of all small κ-filtered colimits. -/

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08

universe w u v

def CardinalSmallType :=
  ∀ (J : Type u) [Category.{v} J] (κ : Cardinal.{w}) [Fact κ.IsRegular], Prop

abbrev CardinalSmall (J : Type u) [Category.{v} J] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop := HasCardinalLT (Arrow J) κ

def CardinalPresentableType :=
  ∀ {C : Type u} [Category.{w} C] (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular], Prop

abbrev CardinalPresentable {C : Type u} [Category.{w} C] (X : C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalPresentable X κ

def CardinalAccessibleCategoryType :=
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular], Prop

abbrev CardinalAccessibleCategory (C : Type u) [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalAccessibleCategory C κ

def CardinalLocallyPresentableType :=
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular], Prop

abbrev CardinalLocallyPresentable (C : Type u) [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalLocallyPresentable C κ

def AccessibleFunctorType :=
  ∀ {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D] (F : C ⥤ D), Prop

abbrev AccessibleFunctor {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    (F : C ⥤ D) : Prop := Functor.IsAccessible.{w} F

def IsCardinalIndType :=
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    ObjectProperty (Aᵒᵖ ⥤ Type w)

/-- The presheaf itself is the vertex of a colimit cocone, so any
isomorphic copy is allowed. Each stage need only be isomorphic to a representable. -/
def IsCardinalInd (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ObjectProperty (Aᵒᵖ ⥤ Type w) :=
  fun P => ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ),
    (yoneda (C := A)).essImage.colimitsOfShape J P

def CardinalIndType :=
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular], Type (w + 1)

abbrev CardinalInd (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :=
  (IsCardinalInd A κ).FullSubcategory

def cardinalIndYonedaType :=
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    A ⥤ CardinalInd A κ

def cardinalIndYoneda (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    A ⥤ CardinalInd A κ :=
  (IsCardinalInd A κ).lift yoneda fun X => by
    refine ⟨PUnit.{w + 1}, inferInstance, ?_, ⟨?_⟩⟩
    · have ht : IsTerminal (PUnit.unit : PUnit.{w + 1}) :=
        IsTerminal.ofUniqueHom (fun y => by cases y; exact 𝟙 _) (fun _ _ => Subsingleton.elim _ _)
      exact ht.isCardinalFiltered κ
    · exact { toColimitPresentation := ColimitPresentation.self (yoneda.obj X)
              prop_diag_obj := fun _ => ⟨X, ⟨Iso.refl _⟩⟩ }

end Specs.JointFoundations.FND08
