import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityNerveImage
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA.AritySkeleton

open Specs.TopicsUA.AritySkeleton (evaluationCoconeValue nerveValue)

/-- The properties of the small arities and their restricted Yoneda nerve. -/
structure NerveProperties (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ] : Prop where
  isSkeleton : IsSkeletonOf (isCardinalPresentable E κ).FullSubcategory
    (AritySkeleton E κ) (equivalence E κ).functor
  inclusionFull : (inclusion E κ).Full
  inclusionFaithful : (inclusion E κ).Faithful
  presentableIffExistsUnique (X : E) : isCardinalPresentable E κ X ↔
    ∃! a : AritySkeleton E κ, Nonempty ((inclusion E κ).obj a ≅ X)
  hasColimitsOfShape (J : Type uJ) [Category.{vJ} J] (hJ : HasCardinalLT (Arrow J) κ) :
    HasColimitsOfShape J (AritySkeleton E κ)
  inclusionPreservesColimitsOfShape (J : Type uJ) [Category.{vJ} J]
    (hJ : HasCardinalLT (Arrow J) κ) : PreservesColimitsOfShape J (inclusion E κ)
  smallIndexArrows (X : E) : Small.{w} (Arrow (CostructuredArrow (inclusion E κ) X))
  indexIsCardinalFiltered (X : E) : IsCardinalFiltered (CostructuredArrow (inclusion E κ) X) κ
  evaluationIsColimit (X : E) : Nonempty (IsColimit (evaluationCoconeValue E κ X))
  nerveFull : (nerveValue E κ).Full
  nerveFaithful : (nerveValue E κ).Faithful
  nervePreservesFilteredColimitsOfShape (J : Type uJ) [Category.{vJ} J]
    [EssentiallySmall.{w} J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (nerveValue E κ)
  preservesLimitsOfShape {W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w}
    (hW : preservesSmallLimits E κ W) (J : Type uJ) [Category.{vJ} J]
    (hJ : HasCardinalLT (Arrow J) κ) : PreservesLimitsOfShape J W
  nerveEssImageIff (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w) :
    (nerveValue E κ).essImage W ↔ preservesSmallLimits E κ W
  nerveEquivalence : ∃ e : E ≌ (preservesSmallLimits E κ).FullSubcategory,
    Nonempty (e.functor ⋙ (preservesSmallLimits E κ).ι ≅ nerveValue E κ)

end TopicsUA.AritySkeleton

namespace Specs.TopicsUA.AritySkeleton

open _root_.TopicsUA _root_.TopicsUA.AritySkeleton

def smallArityNerve : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], NerveProperties.{w, v, u, vJ, uJ} E κ

def typesLocallyPresentable : Prop :=
  ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], IsCardinalLocallyPresentable (Type w) κ

def typesIsCardinalPresentableIff : Prop :=
  ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : Type w),
    IsCardinalPresentable X κ ↔ Cardinal.mk X < κ

def typesArityIff : Prop :=
  ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : Type w),
    Cardinal.mk X < κ ↔ ∃! a : AritySkeleton (Type w) κ,
      Nonempty ((inclusion (Type w) κ).obj a ≅ X)

end Specs.TopicsUA.AritySkeleton
