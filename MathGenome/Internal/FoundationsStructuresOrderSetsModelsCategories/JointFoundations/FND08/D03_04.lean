import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ReflectiveGiraud
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.GeneratorRepresentation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D03_03

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08
universe w u

private theorem reflectiveOfSite (E : Type u) [Category.{w} E]
    (h : Specs.JointFoundations.FND08.IsGrothendieckTopos.{w} E) : GiraudReflective.{w} E := by
  obtain ⟨C, c, J, ⟨e⟩⟩ := h
  obtain ⟨_, ⟨adj, _⟩, _, hlex⟩ := doublePlusReflection.{w,w,w} J
  have : PreservesFiniteLimits (plusPlusSheaf J (Type w)) := hlex
  exact ⟨C, c, e.functor ⋙ sheafToPresheaf J (Type w),
    plusPlusSheaf J (Type w) ⋙ e.inverse, inferInstance, inferInstance,
    ⟨adj.comp e.symm.toAdjunction⟩, inferInstance⟩

private theorem siteOfIntrinsic (E : Type u) [Category.{w} E]
    (H : GiraudIntrinsic.{w} E) : Specs.JointFoundations.FND08.IsGrothendieckTopos.{w} E := by
  have := H.2.1
  obtain ⟨J, hJ, sub, dense⟩ := generatingSite E H
  have : J.Subcanonical := sub
  -- Lift each representing isomorphism through the full sheaf inclusion.
  have : J.yoneda.EssSurj := by
    constructor
    intro F
    obtain ⟨Q, ⟨e⟩⟩ := generatorRepresentation E H J hJ F.obj F.property
    exact ⟨Q, ⟨(sheafToPresheaf J (Type w)).preimageIso
      (X := J.yoneda.obj Q) (Y := F) e⟩⟩
  have : J.yoneda.IsEquivalence := {}
  obtain ⟨I, G, gen⟩ := H.2.2.2.2
  let i := inducedFunctor G
  have : i.IsCoverDense J := (dense I G gen).1
  -- Both the indices and the hom sets from generators live in Type w.
  have : Small.{w} (InducedCategory E G) := inferInstance
  have : ∀ (b : InducedCategory E G) (U : E), Small.{w} (i.obj b ⟶ U) :=
    fun _ _ => inferInstance
  have := denseComparison.{w,w,w,u,w} i J
  exact ⟨InducedCategory E G, inferInstance, i.inducedTopology J,
    ⟨J.yoneda.asEquivalence.trans
      (i.sheafPushforwardContinuous (Type w) (i.inducedTopology J) J).asEquivalence⟩⟩

/-- Giraud's characterization of Grothendieck topoi (FND08-D03-04). -/
theorem giraudCharacterization : Specs.JointFoundations.FND08.giraudCharacterization.{w,u} := by
  intro E inst
  have ab := reflectiveOfSite E
  have bc := reflectiveGiraud.{w,w,u} E
  have ca := siteOfIntrinsic E
  exact ⟨⟨ab, fun h => ca (bc h)⟩, ⟨bc, fun h => ab (ca h)⟩⟩

end JointFoundations.FND08
