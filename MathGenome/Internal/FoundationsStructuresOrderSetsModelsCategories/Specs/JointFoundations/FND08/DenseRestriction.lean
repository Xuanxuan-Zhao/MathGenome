import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

open CategoryTheory
namespace Specs.JointFoundations.FND08

universe uB vB uC vC w

/-- The full inclusion is represented by a fully faithful functor.
The pushforward consists of all composites through images of sieve arrows. -/
def denseCoverCriterion : Prop :=
  ∀ {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    (i : B ⥤ C) [i.Full] [i.Faithful] (J : GrothendieckTopology C)
    [i.IsCoverDense J] {X : B} (S : Sieve X),
    Covers (i.inducedTopology J) S ↔ Covers J (S.functorPushforward i)

/-- Restriction itself needs no size bound on the family of arrows into a given object. -/
def denseRestriction : Prop :=
  ∀ {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    (i : B ⥤ C) [i.Full] [i.Faithful] (J : GrothendieckTopology C)
    [i.IsCoverDense J] (F : Cᵒᵖ ⥤ Type w),
    SiteSheaf J F → SiteSheaf (i.inducedTopology J) (i.op ⋙ F)

end Specs.JointFoundations.FND08
