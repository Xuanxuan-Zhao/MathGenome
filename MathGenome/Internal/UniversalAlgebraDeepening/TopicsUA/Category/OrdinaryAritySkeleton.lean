import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryAritySkeleton
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.FullSubcategory

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA.AritySkeleton

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

theorem isSkeleton :
    IsSkeletonOf (isCardinalPresentable E κ).FullSubcategory
      (AritySkeleton E κ) (equivalence E κ).functor where
  skel := skeleton_skeletal _

instance inclusionFull : (inclusion E κ).Full := by
  unfold inclusion
  infer_instance

instance inclusionFaithful : (inclusion E κ).Faithful := by
  unfold inclusion
  infer_instance

theorem presentable_iff_existsUnique (X : E) :
    isCardinalPresentable E κ X ↔
      ∃! a : AritySkeleton E κ, Nonempty ((inclusion E κ).obj a ≅ X) := by
  constructor
  · intro hX
    let x : (isCardinalPresentable E κ).FullSubcategory := ⟨X, hX⟩
    let a := (equivalence E κ).inverse.obj x
    let e : (inclusion E κ).obj a ≅ X :=
      (isCardinalPresentable E κ).ι.mapIso ((equivalence E κ).counitIso.app x)
    refine ⟨a, ⟨e⟩, ?_⟩
    rintro b ⟨f⟩
    exact (isSkeleton E κ).skel ⟨(inclusion E κ).preimageIso (f.trans e.symm)⟩
  · rintro ⟨a, ⟨e⟩, _⟩
    exact (isCardinalPresentable E κ).prop_of_iso e
      ((isCardinalPresentable E κ).prop_ι_obj ((equivalence E κ).functor.obj a))

variable (J : Type uJ) [Category.{vJ} J]

private theorem colimitsOfShape (hJ : HasCardinalLT (Arrow J) κ) :
    HasColimitsOfShape J (AritySkeleton E κ) ∧
      PreservesColimitsOfShape J (inclusion E κ) := by
  -- A bound on arrows also bounds the objects and each hom type.
  have : Small.{w} (Arrow J) := hJ.small
  have : Small.{w} J := small_of_small_arrow J
  have : LocallySmall.{w} J := locallySmall_of_small_arrow J
  have : EssentiallySmall.{w} J := essentiallySmall_of_small_of_locallySmall J
  have : HasColimitsOfShape J E := hasColimitsOfShape_of_essentiallySmall.{w} J E
  have : HasLimitsOfShape Jᵒᵖ (Type w) :=
    hasLimitsOfShape_of_essentiallySmall.{w} Jᵒᵖ (Type w)
  -- Closure under these colimits makes the full inclusion create them.
  have : (isCardinalPresentable E κ).IsClosedUnderColimitsOfShape J :=
    isClosedUnderColimitsOfShape_isCardinalPresentable E hJ
  refine ⟨Adjunction.hasColimitsOfShape_of_equivalence (equivalence E κ).functor, ?_⟩
  unfold inclusion
  infer_instance

theorem hasColimitsOfShape (hJ : HasCardinalLT (Arrow J) κ) :
    HasColimitsOfShape J (AritySkeleton E κ) :=
  (colimitsOfShape E κ J hJ).1

theorem preservesColimitsOfShape (hJ : HasCardinalLT (Arrow J) κ) :
    PreservesColimitsOfShape J (inclusion E κ) :=
  (colimitsOfShape E κ J hJ).2

end TopicsUA.AritySkeleton
