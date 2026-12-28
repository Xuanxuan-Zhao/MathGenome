import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.DenseRestriction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_03
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory TopologicalSpace Opposite
namespace JointFoundations.FND08

universe w uB vB uC vC

/-- The objects indexing a pointwise right Kan extension are parametrized
by arrows from the subcategory, regardless of the size of the ambient site. -/
private theorem smallStructured {B : Type uB} [Category.{vB} B]
    {C : Type uC} [Category.{vC} C] (i : B ⥤ C)
    [Small.{w} B] [∀ (b : B) (U : C), Small.{w} (i.obj b ⟶ U)] (X : Cᵒᵖ) :
    Small.{w} (StructuredArrow X i.op) := by
  apply small_of_surjective (f := fun a : Σ b, i.obj b ⟶ X.unop =>
    StructuredArrow.mk (T := i.op) (Y := op a.1) a.2.op)
  intro a
  obtain ⟨⟨b⟩, f, rfl⟩ := a.mk_surjective
  exact ⟨⟨b, f.unop⟩, rfl⟩

theorem denseComparison : Specs.JointFoundations.FND08.denseComparison.{w,uB,vB,uC,vC} := by
  intro B _ C _ i _ _ J _ _ _
  let : ∀ X : Cᵒᵖ, Small.{w} (StructuredArrow X i.op) := smallStructured i
  let : ∀ X : Cᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X i.op) (Type w) :=
    fun _ => inferInstance
  exact (i.sheafAdjunctionCocontinuous (Type w) (i.inducedTopology J) J).toEquivalence.isEquivalence_functor

theorem basisComparison : Specs.JointFoundations.FND08.basisComparison.{w,uB,uC} := by
  intro X ι hι b hb
  let i := inducedFunctor b
  let J := Opens.grothendieckTopology X
  let hd : i.IsCoverDense J := TopCat.Opens.coverDense_inducedFunctor hb
  let : Small.{w} (InducedCategory (Opens X) b) := hι
  refine ⟨hd, denseComparison i J, ?_⟩
  intro U S
  refine (denseCoverCriterion i J S).trans ?_
  constructor
  · intro h x hx
    obtain ⟨W, _, ⟨V, f, g, hf, _⟩, hw⟩ := h x hx
    exact ⟨V, f, hf, g.le hw⟩
  · intro h x hx
    obtain ⟨V, f, hf, hv⟩ := h x hx
    exact ⟨i.obj V, i.map f, ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hv⟩

end JointFoundations.FND08
