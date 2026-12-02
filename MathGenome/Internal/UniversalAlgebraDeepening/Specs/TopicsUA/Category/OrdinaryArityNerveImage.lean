import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityDensity
import Mathlib.CategoryTheory.Elements

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TopicsUA.AritySkeleton

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

/-- The presheaves on the arities preserving limits indexed by categories with
fewer than `κ` arrows. The shapes are taken in the arity universe. -/
def preservesSmallLimits :
    ObjectProperty ((AritySkeleton E κ)ᵒᵖ ⥤ Type w) :=
  fun W ↦ ∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ →
    PreservesLimitsOfShape J W

end TopicsUA.AritySkeleton

namespace Specs.TopicsUA.AritySkeleton

open _root_.TopicsUA
open _root_.TopicsUA.AritySkeleton

def elementsIsCardinalFiltered : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w),
    preservesSmallLimits E κ W → IsCardinalFiltered W.Elementsᵒᵖ κ

def nerveOfElementsColimit : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w),
    preservesSmallLimits E κ W →
      Nonempty ((nerveValue E κ).obj
        (colimit ((Functor.Elements.π W).leftOp ⋙ inclusion E κ)) ≅ W)

def nerveEssImageIff : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w),
    (nerveValue E κ).essImage W ↔ preservesSmallLimits E κ W

def nerveEquivalence : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ],
    ∃ e : E ≌ (preservesSmallLimits E κ).FullSubcategory,
      Nonempty (e.functor ⋙ (preservesSmallLimits E κ).ι ≅ nerveValue E κ)

end Specs.TopicsUA.AritySkeleton
