import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Opposites

open CategoryTheory CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08

universe w v i u

def universalCone : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cone D),
    Nonempty (IsLimit s) ↔ Nonempty (IsTerminal s)

def uniqueLimitIso : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s t : Cone D),
    IsLimit s → IsLimit t → ∃! e : s.pt ≅ t.pt, ∀ j, e.hom ≫ t.π.app j = s.π.app j

def representCones : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cone D),
    IsLimit s → ∃ R : D.cones.RepresentableBy s.pt,
      ∀ (A : C) (f : A ⟶ s.pt) (j : J), (R.homEquiv f).app j = f ≫ s.π.app j

def fromConeRepresentation : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (X : C)
    (R : D.cones.RepresentableBy X),
    Nonempty (IsLimit (⟨X, R.homEquiv (𝟙 X)⟩ : Cone D))

def homMapsLimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cone D),
    IsLimit s → ∀ A : C, Nonempty (IsLimit ((coyoneda.obj (op A)).mapCone s))

def emptyLimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] [IsEmpty J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cone D),
    Nonempty (IsLimit s) ↔ Nonempty (IsTerminal s.pt)

def universalCocone : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cocone D),
    Nonempty (IsColimit s) ↔ Nonempty (IsInitial s)

def uniqueColimitIso : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s t : Cocone D),
    IsColimit s → IsColimit t → ∃! e : s.pt ≅ t.pt, ∀ j, s.ι.app j ≫ e.hom = t.ι.app j

def representCocones : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cocone D),
    IsColimit s → ∃ R : D.cocones.CorepresentableBy s.pt,
      ∀ (A : C) (f : s.pt ⟶ A) (j : J), (R.homEquiv f).app j = s.ι.app j ≫ f

def fromCoconeRepresentation : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (X : C)
    (R : D.cocones.CorepresentableBy X),
    Nonempty (IsColimit (⟨X, R.homEquiv (𝟙 X)⟩ : Cocone D))

def homMapsColimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cocone D),
    IsColimit s → ∀ A : C, Nonempty (IsLimit ((yoneda.obj A).mapCone s.op))

def emptyColimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] [IsEmpty J] {C : Type u} [Category.{v} C] {D : J ⥤ C} (s : Cocone D),
    Nonempty (IsColimit s) ↔ Nonempty (IsInitial s.pt)


def oppositeColimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : J ⥤ C}
    (s : Cocone D), Nonempty (IsColimit s) ↔ Nonempty (IsLimit s.op)

/-- The cone whose vertex is the subtype of compatible tuples and whose legs
are coordinate evaluation. -/
def compatibleTupleLimit : Prop :=
  ∀ {J : Type i} [Category.{w} J] (D : J ⥤ Type (max i u)),
    Nonempty (IsLimit (Types.limitCone D))

end Specs.JointFoundations.FND08
