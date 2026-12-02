import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.RegularFilteredLimits
import Mathlib.CategoryTheory.Presentable.Limits

open CategoryTheory CategoryTheory.Limits

universe w x i vᵢ b vᵦ s

namespace TopicsUA

/-- The inclusion poset of subsets of size less than a regular cardinal is filtered
at that cardinal. -/
theorem smallSubsetsIsCardinalFiltered (X : Type x) (κ : Cardinal.{x}) [Fact κ.IsRegular] :
    IsCardinalFiltered (HasCardinalLT.Set X κ) κ :=
  inferInstance

/-- The inclusion cocone of the subsets of size less than a regular cardinal is
colimiting. -/
theorem smallSubsetsInclusionIsColimit (X : Type x) (κ : Cardinal.{x})
    [Fact κ.IsRegular] : Nonempty (IsColimit (HasCardinalLT.Set.cocone X κ)) :=
  ⟨HasCardinalLT.Set.isColimitCocone X κ (Cardinal.IsRegular.aleph0_le Fact.out)⟩

/-- In sets, regular filtered colimits commute with limits whose indexing category
has fewer arrows than the regular cardinal. -/
theorem isIsoRegularFilteredColimitLimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {I : Type i} [Category.{vᵢ} I] [IsCardinalFiltered I κ]
    {B : Type b} [Category.{vᵦ} B] [HasColimitsOfShape I (Type s)]
    [HasLimitsOfShape B (Type s)] (hB : HasCardinalLT (Arrow B) κ)
    (D : I × B ⥤ Type s) :
    IsIso (colimitLimitToLimitColimit (CategoryTheory.Prod.swap B I ⋙ D)) := by
  let F := Functor.curry.obj (CategoryTheory.Prod.swap B I ⋙ D)
  let c := lim.cone (evaluation B (Type s))
  let t := colim.coconeFlip F
  have hc (Y : B ⥤ Type s) :
      IsLimit (((evaluation (B ⥤ Type s) (Type s)).obj Y).mapCone c) :=
    limit.isLimit Y
  have ht (j : B) : IsColimit (((evaluation B (Type s)).obj j).mapCocone t) :=
    colimit.isColimit (F.obj j)

  -- Align the cardinal and the small model of the colimit shape.
  let κ' := Cardinal.lift.{max i vᵢ} κ
  have : Fact κ'.IsRegular := ⟨(Fact.out : κ.IsRegular).lift⟩
  have : IsCardinalFiltered I κ' :=
    ⟨fun G hG ↦ ⟨IsCardinalFiltered.cocone (κ := κ) G (by simpa [κ'] using hG)⟩⟩
  let e := equivSmallModel.{max w i vᵢ} I
  have := IsCardinalFiltered.of_equivalence κ' e
  have ht' : IsColimit (lim.mapCocone t) := by
    apply IsColimit.ofWhiskerEquivalence e.symm
    exact Functor.Accessible.Limits.isColimitMapCocone c hc κ' (by simpa [κ'] using hB)
      (t.whisker e.inverse) (fun j ↦ (ht j).whiskerEquivalence e.symm)

  have h : IsIso (colimitLimToLimitColim F) :=
    (colimit.isColimit (F.flip ⋙ lim)).nonempty_isColimit_iff_isIso_desc.mp ⟨ht'⟩
  have hComparison :
      colimitLimitToLimitColimit (CategoryTheory.Prod.swap B I ⋙ D) =
        colimitLimToLimitColim F := by
    apply colimit.hom_ext
    intro j
    apply limit.hom_ext
    intro k
    simp only [Category.assoc, ι_colimitLimitToLimitColimit_π]
    exact (ι_colimitToLimit_π F k j).symm
  rwa [hComparison]

end TopicsUA
