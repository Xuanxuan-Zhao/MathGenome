import Mathlib.CategoryTheory.Presentable.LocallyPresentable

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

/-- The small skeleton of the full subcategory of `κ`-presentable objects. -/
abbrev AritySkeleton : Type w :=
  Skeleton (SmallModel.{w} (isCardinalPresentable E κ).FullSubcategory)

namespace AritySkeleton

/-- The chosen skeleton is equivalent to the full subcategory of presentable objects. -/
noncomputable def equivalence :
    AritySkeleton E κ ≌ (isCardinalPresentable E κ).FullSubcategory :=
  (skeletonEquivalence _).trans (equivSmallModel.{w} _).symm

/-- The inclusion of the chosen arities into the ambient category. -/
noncomputable def inclusion : AritySkeleton E κ ⥤ E :=
  (equivalence E κ).functor ⋙ (isCardinalPresentable E κ).ι

end AritySkeleton
end TopicsUA

namespace Specs.TopicsUA.AritySkeleton

open _root_.TopicsUA
open _root_.TopicsUA.AritySkeleton

def isSkeleton : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ],
    IsSkeletonOf (isCardinalPresentable E κ).FullSubcategory
      (AritySkeleton E κ) (equivalence E κ).functor

def inclusionFull : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], (inclusion E κ).Full

def inclusionFaithful : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], (inclusion E κ).Faithful

def presentableIffExistsUnique : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (X : E),
    isCardinalPresentable E κ X ↔
      ∃! a : AritySkeleton E κ, Nonempty ((inclusion E κ).obj a ≅ X)

def hasColimitsOfShape : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ]
    (J : Type uJ) [Category.{vJ} J], HasCardinalLT (Arrow J) κ →
    HasColimitsOfShape J (AritySkeleton E κ)

def preservesColimitsOfShape : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ]
    (J : Type uJ) [Category.{vJ} J], HasCardinalLT (Arrow J) κ →
    PreservesColimitsOfShape J (inclusion E κ)

end Specs.TopicsUA.AritySkeleton
