import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.GenericPoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LocaleAdjunction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

open CategoryTheory TopologicalSpace
universe u
namespace Specs.JointFoundations.FND07.Recovery
open Frames LocaleAdjunction PointTopology
attribute [local instance] pointTopology
noncomputable section

def soberSpaces : ObjectProperty TopCat.{u} := fun X => sober X
def spatialLocales : ObjectProperty Locale.{u} := fun L => Spatial L

abbrev SoberTop := soberSpaces.{u}.FullSubcategory
abbrev SpatialLoc := spatialLocales.{u}.FullSubcategory

def opensFunctor (h : ∀ X : TopCat.{u}, spatialLocales (omega.obj X)) :
    SoberTop.{u} ⥤ SpatialLoc.{u} where
  obj X := ⟨omega.obj X.obj, h X.obj⟩
  map f := ObjectProperty.homMk (omega.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

def pointsFunctor (h : ∀ L : Locale.{u}, soberSpaces (pt.obj L)) :
    SpatialLoc.{u} ⥤ SoberTop.{u} where
  obj L := ⟨pt.obj L.obj, h L.obj⟩
  map f := ObjectProperty.homMk (pt.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restricted adjunction has invertible unit and counit with the
original evaluation and sigma formulas. -/
def recovery : Prop :=
  ∃ (h : ∀ X : TopCat.{u}, spatialLocales (omega.obj X))
    (k : ∀ L : Locale.{u}, soberSpaces (pt.obj L))
    (A : opensFunctor h ⊣ pointsFunctor k),
    (∀ (X : SoberTop.{u}) (x : X.obj) (U : Opens X.obj),
      (id (α := Point (Opens X.obj)) ((A.unit.app X).hom x)) U ↔ x ∈ U) ∧
    (∀ (L : SpatialLoc.{u}) (a : L.obj),
      ((A.counit.app L).hom.unop.hom a : Opens (Point L.obj)).carrier = sigma a) ∧
    IsIso A.unit ∧ IsIso A.counit ∧
    ∃ E : SoberTop.{u} ≌ SpatialLoc.{u}, E.functor = opensFunctor h ∧
      E.inverse = pointsFunctor k ∧ HEq E.toAdjunction A

end
end Specs.JointFoundations.FND07.Recovery
