import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.PresentableComplete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.AccessibleRight
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_04
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory Limits
namespace JointFoundations.FND08
universe w u v z

theorem hasRightAdjointIffPreservesColimits :
    Specs.JointFoundations.FND08.hasRightAdjointIffPreservesColimits.{w,u,v,z} :=
  cocontinuousAdjoint

theorem locallyPresentableComplete :
    Specs.JointFoundations.FND08.locallyPresentableComplete.{w,u} :=
  presentableComplete

/-- Use only the small generating family at the chosen rank. -/
private theorem solutionFamilyAtRank
    {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    (G : C ⥤ D) (d : D) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [G.IsCardinalAccessible κ]
    [IsCardinalPresentable d κ] :
    ∃ (ι : Type w) (B : ι → StructuredArrow d G),
      Specs.JointFoundations.FND08.WeaklyInitialFamily B := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  let I := Σ a : Subtype P, d ⟶ G.obj a.val
  let B : I → StructuredArrow d G := fun x => StructuredArrow.mk x.2
  let e := equivShrink.{w} I
  refine ⟨Shrink.{w} I, B ∘ e.symm, ?_⟩
  intro X
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X.right
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimitOfPreserves G p.isColimit) X.hom
  let i : I := ⟨⟨p.diag.obj j, p.prop_diag_obj j⟩, f⟩
  refine ⟨e i, ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply]
  exact ⟨StructuredArrow.homMk (p.ι.app j) hf⟩

theorem hasLeftAdjointIffPreservesLimitsAndAccessible :
    Specs.JointFoundations.FND08.hasLeftAdjointIffPreservesLimitsAndAccessible.{w,u,v} := by
  intro C _ D _ _ _ G
  constructor
  · intro h
    obtain ⟨F, ⟨a⟩⟩ := h.exists_leftAdjoint
    exact ⟨inferInstance, accessibleRight a⟩
  rintro ⟨hl, ha⟩
  have : HasLimitsOfSize.{w,w} C := presentableComplete C
  refine ⟨leftAdjointOfSolutionFamilies.{w} G ?_⟩
  intro d
  obtain ⟨κ, hk, hC⟩ := IsLocallyPresentable.exists_cardinal C
  obtain ⟨μ, hm, hD⟩ := IsLocallyPresentable.exists_cardinal D
  obtain ⟨ν, hn, hG⟩ := Functor.IsAccessible.exists_cardinal.{w} G
  obtain ⟨θ, ht, _, hd⟩ := eventuallyPresentable μ hD d
  have : Fact θ.IsRegular := ⟨ht⟩
  have : Fact (κ ⊔ ν).IsRegular :=
    ⟨iteInduction (fun _ => Fact.out) (fun _ => Fact.out)⟩
  have : Fact ((κ ⊔ ν) ⊔ θ).IsRegular :=
    ⟨iteInduction (fun _ => Fact.out) (fun _ => Fact.out)⟩
  let ρ := (κ ⊔ ν) ⊔ θ
  have := locallyPresentableEnlargement C κ ρ hC (le_sup_left.trans le_sup_left)
  have := G.isCardinalAccessible_of_le (show ν ≤ ρ from le_sup_right.trans le_sup_left)
  have := hd ρ le_sup_right
  exact solutionFamilyAtRank G d ρ

end JointFoundations.FND08
