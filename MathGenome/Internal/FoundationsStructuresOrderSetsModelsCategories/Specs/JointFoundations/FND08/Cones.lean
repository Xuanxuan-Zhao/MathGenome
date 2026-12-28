import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! FND08-C02-02 and FND08-C02-04. Shapes, sources and targets have
independent object and morphism universes. A cone isomorphism commutes
with every leg. Strict lifts are unique as entire cones or cocones. -/

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe w v v' i u u'

def ConesType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C),
    Type (max i u v)

abbrev Cones {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C) :
    Type (max i u v) :=
  Cone K

def ConeMapsType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cone K),
    Type v

abbrev ConeMaps {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cone K) :
    Type v :=
  s ⟶ t

def LimitWitnessType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cone K),
    Type (max i u v)

abbrev LimitWitness {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cone K) :
    Type (max i u v) :=
  IsLimit s

def ImageConeType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cone K),
    Cone (K ⋙ F)

abbrev ImageCone {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cone K) :
    Cone (K ⋙ F) :=
  F.mapCone s

def PreservesDiagramLimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev PreservesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  PreservesLimit K F

def ReflectsDiagramLimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev ReflectsDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F

def CreatesDiagramLimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev CreatesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F ∧
    ∀ t : Cone (K ⋙ F), IsLimit t →
      ∃ s : Cone K, Nonempty (F.mapCone s ≅ t)

def CreatesShapeLimitsType :=
  ∀ (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev CreatesShapeLimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, CreatesDiagramLimit K F

def StrictlyCreatesDiagramLimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev StrictlyCreatesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F ∧
    ∀ t : Cone (K ⋙ F), IsLimit t →
      ∃! s : Cone K, F.mapCone s = t

def StrictlyCreatesShapeLimitsType :=
  ∀ (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev StrictlyCreatesShapeLimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, StrictlyCreatesDiagramLimit K F

def CoconesType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C),
    Type (max i u v)

abbrev Cocones {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C) :
    Type (max i u v) :=
  Cocone K

def CoconeMapsType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cocone K),
    Type v

abbrev CoconeMaps {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cocone K) :
    Type v :=
  s ⟶ t

def ColimitWitnessType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cocone K),
    Type (max i u v)

abbrev ColimitWitness {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cocone K) :
    Type (max i u v) :=
  IsColimit s

def ImageCoconeType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cocone K),
    Cocone (K ⋙ F)

abbrev ImageCocone {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cocone K) :
    Cocone (K ⋙ F) :=
  F.mapCocone s

def PreservesDiagramColimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev PreservesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  PreservesColimit K F

def ReflectsDiagramColimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev ReflectsDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F

def CreatesDiagramColimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev CreatesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F ∧
    ∀ t : Cocone (K ⋙ F), IsColimit t →
      ∃ s : Cocone K, Nonempty (F.mapCocone s ≅ t)

def CreatesShapeColimitsType :=
  ∀ (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev CreatesShapeColimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, CreatesDiagramColimit K F

def StrictlyCreatesDiagramColimitType :=
  ∀ {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D),
    Prop

abbrev StrictlyCreatesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F ∧
    ∀ t : Cocone (K ⋙ F), IsColimit t →
      ∃! s : Cocone K, F.mapCocone s = t

def StrictlyCreatesShapeColimitsType :=
  ∀ (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev StrictlyCreatesShapeColimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, StrictlyCreatesDiagramColimit K F

end Specs.JointFoundations.FND08
