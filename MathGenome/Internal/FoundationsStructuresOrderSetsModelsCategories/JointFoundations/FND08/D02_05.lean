import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_05
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Adjunction.Comma

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08
universe w v u v' u'

abbrev WeaklyInitialFamily {C : Type u} [Category.{v} C] {ι : Type w} (B : ι → C) : Prop :=
  Specs.JointFoundations.FND08.WeaklyInitialFamily B

theorem initialOfWeaklyInitialFamily :
    Specs.JointFoundations.FND08.initialOfWeaklyInitialFamily.{w,v,u} := by
  intro C _ _ _ ι B hB
  -- The product exists even for empty ι, in which case hB applied to it is impossible.
  obtain ⟨W, hW⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts (B := B) hB
  exact hasInitial_of_weakly_initial_and_hasWideEqualizers.{w} hW

theorem leftAdjointOfSolutionFamilies :
    Specs.JointFoundations.FND08.leftAdjointOfSolutionFamilies.{w,v,u,v',u'} := by
  intro C _ D _ _ _ _ G _ h
  have : ∀ d : D, HasInitial (StructuredArrow d G) := by
    intro d
    obtain ⟨ι, B, hB⟩ := h d
    -- The projection creates limits preserved by G, and is faithful.
    have : HasLimitsOfSize.{w,w} (StructuredArrow d G) := inferInstance
    have : LocallySmall.{w} (StructuredArrow d G) := inferInstance
    exact initialOfWeaklyInitialFamily B hB
  exact ⟨leftAdjointOfStructuredArrowInitials G, ⟨adjunctionOfStructuredArrowInitials G⟩⟩

end JointFoundations.FND08
