import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryAritySkeleton
import Mathlib.CategoryTheory.ShrinkYoneda

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace Specs.TopicsUA.AritySkeleton

open _root_.TopicsUA
open _root_.TopicsUA.AritySkeleton

section

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

/-- The cocone of all maps from arities into the given object. -/
noncomputable def evaluationCoconeValue (X : E) :
    Cocone (CostructuredArrow.proj (inclusion E κ) X ⋙ inclusion E κ) where
  pt := X
  ι :=
    { app := fun a ↦ a.hom
      naturality := fun a b f ↦ by
        change (inclusion E κ).map f.left ≫ b.hom = a.hom ≫ 𝟙 X
        rw [Category.comp_id]
        exact CostructuredArrow.w f }

/-- Restriction of Yoneda to the chosen arities, with hom-sets represented in `Type w`. -/
noncomputable def nerveValue : E ⥤ (AritySkeleton E κ)ᵒᵖ ⥤ Type w :=
  shrinkYoneda.{w} ⋙ (Functor.whiskeringLeft _ _ _).obj (inclusion E κ).op

end

set_option linter.checkUnivs false in
def evaluationCoconeType :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (X : E),
    Cocone (CostructuredArrow.proj (inclusion E κ) X ⋙ inclusion E κ)

set_option linter.checkUnivs false in
def nerveType :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], E ⥤ (AritySkeleton E κ)ᵒᵖ ⥤ Type w

def smallIndexArrows : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (X : E),
    Small.{w} (Arrow (CostructuredArrow (inclusion E κ) X))

def indexIsCardinalFiltered : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (X : E),
    IsCardinalFiltered (CostructuredArrow (inclusion E κ) X) κ

def evaluationIsColimit : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (X : E),
    Nonempty (IsColimit (evaluationCoconeValue E κ X))

def nerveFull : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], (nerveValue E κ).Full

def nerveFaithful : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], (nerveValue E κ).Faithful

def nervePreservesFilteredColimitsOfShape : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (J : Type uJ) [Category.{vJ} J]
    [EssentiallySmall.{w} J] [IsCardinalFiltered J κ],
    PreservesColimitsOfShape J (nerveValue E κ)

end Specs.TopicsUA.AritySkeleton
