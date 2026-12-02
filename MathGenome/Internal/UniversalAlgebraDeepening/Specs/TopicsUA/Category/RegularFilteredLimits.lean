import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory CategoryTheory.Limits

universe w x i vᵢ b vᵦ s

namespace TopicsUA.Specs

/-- The inclusion poset of subsets of size less than `κ` is `κ`-filtered. -/
def smallSubsetsIsCardinalFiltered : Prop :=
  ∀ (X : Type x) (κ : Cardinal.{x}) [Fact κ.IsRegular],
    IsCardinalFiltered (HasCardinalLT.Set X κ) κ

/-- The inclusions of these subsets exhibit `X` as their colimit. -/
def smallSubsetsInclusionIsColimit : Prop :=
  ∀ (X : Type x) (κ : Cardinal.{x}) [Fact κ.IsRegular],
    Nonempty (IsColimit (HasCardinalLT.Set.cocone X κ))

/-- The canonical comparison for a `κ`-filtered colimit and a limit
indexed by a category with fewer than `κ` arrows. The shape instances exist
in the category of types whenever the respective shapes are small in its
universe. -/
def isIsoRegularFilteredColimitLimit : Prop :=
  ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {I : Type i} [Category.{vᵢ} I] [IsCardinalFiltered I κ]
    {B : Type b} [Category.{vᵦ} B] [HasColimitsOfShape I (Type s)]
    [HasLimitsOfShape B (Type s)] (_ : HasCardinalLT (Arrow B) κ)
    (D : I × B ⥤ Type s),
    IsIso (colimitLimitToLimitColimit (CategoryTheory.Prod.swap B I ⋙ D))

end TopicsUA.Specs
