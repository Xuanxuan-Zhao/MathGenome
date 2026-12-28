import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Spaces

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08

universe w v u

def CoversType := ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C) (S : Sieve X), Prop

abbrev Covers {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C) (S : Sieve X) : Prop :=
  S ∈ J X

def MatchingType := ∀ {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w), Type (max u v w)

abbrev Matching {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) : Type (max u v w) :=
  (S.functor ⋙ uliftFunctor.{w,v}) ⟶ (F ⋙ uliftFunctor.{v,w})

def matchingValuesType := ∀ {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (a : Matching S F), Presieve.FamilyOfElements F S.arrows

abbrev matchingValues {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (a : Matching S F) : Presieve.FamilyOfElements F S.arrows :=
  fun Y g hg => (a.app (op Y) (ULift.up ⟨g, hg⟩)).down

def siteRestrictionType := ∀ {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (t : F.obj (op X)), Matching S F

abbrev siteRestriction {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (t : F.obj (op X)) : Matching S F :=
  {
    app Y := ↾fun g => ULift.up (F.map g.down.val.op t)
    naturality := by
      intro Y Z h
      ext g
      change ULift.up (F.map (h.unop ≫ g.down.val).op t) =
        ULift.up (F.map h (F.map g.down.val.op t))
      rw [op_comp, F.map_comp]
      rfl
  }

def SiteSeparatedType := ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w), Prop

abbrev SiteSeparated {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), Covers J S → Function.Injective (siteRestriction S F)

def SiteSheafType := ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w), Prop

abbrev SiteSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), Covers J S → Function.Bijective (siteRestriction S F)

def SetSheavesType := ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C), Type (max u v (w+1))

abbrev SetSheaves {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : Type (max u v (w+1)) :=
  Sheaf J (Type w)

def pullback_membership : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} {Y Z : C} (S : Sieve X) (f : Y ⟶ X) (g : Z ⟶ Y), S.pullback f g ↔ S (g ≫ f)

def cover_axioms : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C),
    Covers J (⊤ : Sieve X) ∧
    (∀ {Y : C} (f : Y ⟶ X) (S : Sieve X), Covers J S → Covers J (S.pullback f)) ∧
    (∀ S T : Sieve X, Covers J S →
      (∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → Covers J (T.pullback f)) → Covers J T)

def matching_correspondence : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w),
    (∀ a : Matching S F, (matchingValues S F a).Compatible) ∧
    (∀ y : Presieve.FamilyOfElements F S.arrows, y.Compatible →
      ∃! a : Matching S F, matchingValues S F a = y)

def restriction_values : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (t : F.obj (op X)) {Y : C} (g : Y ⟶ X) (hg : S g),
    matchingValues S F (siteRestriction S F t) g hg = F.map g.op t

def siteSeparated_iff : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w), SiteSeparated J F ↔ Presieve.IsSeparated J F

def siteSheaf_iff : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w), SiteSheaf J F ↔ Presheaf.IsSheaf J F

def opens_cover_iff : Prop :=
  ∀ (T : Type u) [TopologicalSpace T] (U : TopologicalSpace.Opens T) (S : Sieve U),
    Covers (Opens.grothendieckTopology T) S ↔
      ∀ t ∈ U, ∃ (V : TopologicalSpace.Opens T) (i : V ⟶ U), S i ∧ t ∈ V

end Specs.JointFoundations.FND08
