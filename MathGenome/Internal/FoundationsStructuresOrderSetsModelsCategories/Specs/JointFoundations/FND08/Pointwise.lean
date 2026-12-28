import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe i w a b u v

/- The object-indexed family is represented by one cone per object.
Equality after evaluation fixes both the vertex and every leg. -/
def PointwiseLimits : Prop :=
  ∀ {J : Type i} [Category.{w} J] {A : Type a} [Category.{b} A]
    {C : Type u} [Category.{v} C] (D : J ⥤ A ⥤ C)
    (c : ∀ x : A, Cone (D ⋙ (evaluation A C).obj x)),
    (∀ x, IsLimit (c x)) →
    (∃! s : Cone D, ∀ x, ((evaluation A C).obj x).mapCone s = c x) ∧
    (∀ s : Cone D, (∀ x, ((evaluation A C).obj x).mapCone s = c x) →
      Nonempty (IsLimit s)) ∧
    (∀ x, PreservesLimit D ((evaluation A C).obj x))

def PointwiseColimits : Prop :=
  ∀ {J : Type i} [Category.{w} J] {A : Type a} [Category.{b} A]
    {C : Type u} [Category.{v} C] (D : J ⥤ A ⥤ C)
    (c : ∀ x : A, Cocone (D ⋙ (evaluation A C).obj x)),
    (∀ x, IsColimit (c x)) →
    (∃! s : Cocone D, ∀ x, ((evaluation A C).obj x).mapCocone s = c x) ∧
    (∀ s : Cocone D, (∀ x, ((evaluation A C).obj x).mapCocone s = c x) →
      Nonempty (IsColimit s)) ∧
    (∀ x, PreservesColimit D ((evaluation A C).obj x))

end Specs.JointFoundations.FND08
