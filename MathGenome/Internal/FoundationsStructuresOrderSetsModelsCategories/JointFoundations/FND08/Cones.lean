import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones

/-! FND08-C02-02 and FND08-C02-04. Shapes, sources and targets have
independent object and morphism universes. A cone isomorphism commutes
with every leg. Strict lifts are unique as entire cones or cocones. -/

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe w v v' i u u'

abbrev Cones {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C) :
    Type (max i u v) :=
  Cone K

abbrev ConeMaps {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cone K) :
    Type v :=
  s ⟶ t

abbrev LimitWitness {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cone K) :
    Type (max i u v) :=
  IsLimit s

abbrev ImageCone {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cone K) :
    Cone (K ⋙ F) :=
  F.mapCone s

abbrev PreservesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  PreservesLimit K F

abbrev ReflectsDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F

abbrev CreatesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F ∧
    ∀ t : Cone (K ⋙ F), IsLimit t →
      ∃ s : Cone K, Nonempty (F.mapCone s ≅ t)

abbrev CreatesShapeLimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, CreatesDiagramLimit K F

abbrev StrictlyCreatesDiagramLimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsLimit K F ∧
    ∀ t : Cone (K ⋙ F), IsLimit t →
      ∃! s : Cone K, F.mapCone s = t

abbrev StrictlyCreatesShapeLimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, StrictlyCreatesDiagramLimit K F

abbrev Cocones {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] (K : J ⥤ C) :
    Type (max i u v) :=
  Cocone K

abbrev CoconeMaps {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s t : Cocone K) :
    Type v :=
  s ⟶ t

abbrev ColimitWitness {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {K : J ⥤ C} (s : Cocone K) :
    Type (max i u v) :=
  IsColimit s

abbrev ImageCocone {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : J ⥤ C} (F : C ⥤ D) (s : Cocone K) :
    Cocone (K ⋙ F) :=
  F.mapCocone s

abbrev PreservesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  PreservesColimit K F

abbrev ReflectsDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F

abbrev CreatesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F ∧
    ∀ t : Cocone (K ⋙ F), IsColimit t →
      ∃ s : Cocone K, Nonempty (F.mapCocone s ≅ t)

abbrev CreatesShapeColimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, CreatesDiagramColimit K F

abbrev StrictlyCreatesDiagramColimit {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : J ⥤ C) (F : C ⥤ D) :
    Prop :=
  ReflectsColimit K F ∧
    ∀ t : Cocone (K ⋙ F), IsColimit t →
      ∃! s : Cocone K, F.mapCocone s = t

abbrev StrictlyCreatesShapeColimits (J : Type i) [Category.{w} J] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Prop :=
  ∀ K : J ⥤ C, StrictlyCreatesDiagramColimit K F

variable {J : Type i} [Category.{w} J] {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D] {K : J ⥤ C} {F : C ⥤ D}

/-- Reflection applies to every compatible lift, including lifts other
than the one supplied by existence. -/
theorem CreatesDiagramLimit.isLimitOfLift (h : CreatesDiagramLimit K F)
    {s : Cone K} {t : Cone (K ⋙ F)} (ht : IsLimit t) (e : F.mapCone s ≅ t) :
    Nonempty (IsLimit s) :=
  h.1.reflects (ht.ofIsoLimit e.symm)

theorem CreatesDiagramColimit.isColimitOfLift (h : CreatesDiagramColimit K F)
    {s : Cocone K} {t : Cocone (K ⋙ F)} (ht : IsColimit t) (e : F.mapCocone s ≅ t) :
    Nonempty (IsColimit s) :=
  h.1.reflects (ht.ofIsoColimit e.symm)

theorem StrictlyCreatesDiagramLimit.creates (h : StrictlyCreatesDiagramLimit K F) :
    CreatesDiagramLimit K F := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨s, hs, _⟩ := h.2 t ht
  exact ⟨s, ⟨eqToIso hs⟩⟩

theorem StrictlyCreatesDiagramColimit.creates (h : StrictlyCreatesDiagramColimit K F) :
    CreatesDiagramColimit K F := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨s, hs, _⟩ := h.2 t ht
  exact ⟨s, ⟨eqToIso hs⟩⟩

end JointFoundations.FND08
