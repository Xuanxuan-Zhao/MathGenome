import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointwise
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe i w a b u v

def fullyFaithfulReflectsLimitsAndColimits : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type a} [Category.{b} C]
    {D : Type u} [Category.{v} D] (F : C ⥤ D), IsFull F → IsFaithful F →
    ∀ K : J ⥤ C, ReflectsDiagramLimit K F ∧ ReflectsDiagramColimit K F

/-- Creation includes reflection. We also state the consequence for every
compatible lift explicitly, in both directions of variance. -/
def equivalenceTransport : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type a} [Category.{b} C]
    {D : Type u} [Category.{v} D] (F : C ⥤ D), HasQuasiInverse F →
    ∀ K : J ⥤ C, PreservesDiagramLimit K F ∧ PreservesDiagramColimit K F ∧
      CreatesDiagramLimit K F ∧ CreatesDiagramColimit K F ∧
      (∀ (t : Cone (K ⋙ F)), IsLimit t → ∀ s : Cone K,
        (F.mapCone s ≅ t) → Nonempty (IsLimit s)) ∧
      (∀ (t : Cocone (K ⋙ F)), IsColimit t → ∀ s : Cocone K,
        (F.mapCocone s ≅ t) → Nonempty (IsColimit s))

/-- The object-indexed forgetful operation sends a cone to its family
of evaluations. PointwiseLimits and its dual require a unique exact
lift of each limiting family, universality and preservation by evaluation. -/
def functorCategoryTransport : Prop :=
  PointwiseLimits.{i,w,a,b,u,v} ∧ PointwiseColimits.{i,w,a,b,u,v} ∧
  ∀ {J : Type i} [Category.{w} J] {A : Type a} [Category.{b} A]
    {C : Type u} [Category.{v} C] (D : J ⥤ A ⥤ C),
    ((∀ x, HasLimit (D ⋙ (evaluation A C).obj x)) → HasLimit D) ∧
    ((∀ x, HasColimit (D ⋙ (evaluation A C).obj x)) → HasColimit D)

end Specs.JointFoundations.FND08
