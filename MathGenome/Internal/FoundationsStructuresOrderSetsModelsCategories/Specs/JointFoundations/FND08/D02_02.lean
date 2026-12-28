import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IndCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IndElements

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08
universe w u

def indFunctors (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (E : Type u) [Category.{w} E] : ObjectProperty (CardinalInd A κ ⥤ E) :=
  fun G => G.IsCardinalAccessible κ

def indRestriction (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (E : Type u) [Category.{w} E] : (indFunctors A κ E).FullSubcategory ⥤ (A ⥤ E) :=
  (indFunctors A κ E).ι ⋙ (Functor.whiskeringLeft A _ E).obj (cardinalIndYoneda A κ)

def indCompletionType : Prop :=
  isCardinalInd_iffType.{w} ∧ cardinalIndClosedType.{w} ∧ cardinalIndAccessibleType.{w} ∧
  cardinalIndPresentable_iffType.{w} ∧ cardinalIndOfRetractType.{w} ∧
  cardinalIndRepresentableType.{w} ∧
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (E : Type u) [Category.{w} E] [HasCardinalFilteredColimits E κ],
    (indRestriction A κ E).IsEquivalence ∧
    ∀ F : A ⥤ E, ∃ G : (indFunctors A κ E).FullSubcategory,
      Nonempty ((indRestriction A κ E).obj G ≅ F) ∧
      ∀ P : CardinalInd A κ, ∃ t : elementsProjection P.obj ⋙ F ⟶
        (Functor.const _).obj (G.obj.obj P), Nonempty (IsColimit (Cocone.mk _ t))

end Specs.JointFoundations.FND08
