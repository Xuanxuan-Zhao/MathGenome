import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DenseRestriction

open CategoryTheory
namespace JointFoundations.FND08

universe uB vB uC vC w

/-- The full inclusion is represented by a fully faithful functor.
The pushforward consists of all composites through images of sieve arrows. -/
theorem denseCoverCriterion :
  ∀ {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    (i : B ⥤ C) [i.Full] [i.Faithful] (J : GrothendieckTopology C)
    [i.IsCoverDense J] {X : B} (S : Sieve X),
    Covers (i.inducedTopology J) S ↔ Covers J (S.functorPushforward i) := by
  intro B _ C _ i _ _ J _ X S
  exact i.mem_inducedTopology_iff_of_isCoverDense J S

/-- Restriction itself needs no size bound on the family of arrows into a given object. -/
theorem denseRestriction :
  ∀ {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    (i : B ⥤ C) [i.Full] [i.Faithful] (J : GrothendieckTopology C)
    [i.IsCoverDense J] (F : Cᵒᵖ ⥤ Type w),
    SiteSheaf J F → SiteSheaf (i.inducedTopology J) (i.op ⋙ F) := by
  intro B _ C _ i _ _ J _ F hF
  apply (siteSheaf_iff _ _).mpr
  exact i.op_comp_isSheaf_of_isSheaf (i.inducedTopology J) J F ((siteSheaf_iff J F).mp hF)

end JointFoundations.FND08
