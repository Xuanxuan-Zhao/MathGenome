import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Categories

/-! FND08-C06. Lift both presheaves to a common set universe so that the
matching condition also works for categories with large hom types. -/

open CategoryTheory Opposite
namespace JointFoundations.FND08

universe w v u

abbrev Covers {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C) (S : Sieve X) : Prop :=
  S ∈ J X

abbrev Matching {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) : Type (max u v w) :=
  (S.functor ⋙ uliftFunctor.{w,v}) ⟶ (F ⋙ uliftFunctor.{v,w})

abbrev matchingValues {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (a : Matching S F) : Presieve.FamilyOfElements F S.arrows :=
  fun Y g hg => (a.app (op Y) (ULift.up ⟨g, hg⟩)).down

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

abbrev SiteSeparated {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), Covers J S → Function.Injective (siteRestriction S F)

abbrev SiteSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), Covers J S → Function.Bijective (siteRestriction S F)

abbrev SetSheaves {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : Type (max u v (w+1)) :=
  Sheaf J (Type w)

theorem pullback_membership {C : Type u} [Category.{v} C] {X : C} {Y Z : C} (S : Sieve X) (f : Y ⟶ X) (g : Z ⟶ Y) : S.pullback f g ↔ S (g ≫ f) :=
  Iff.rfl

theorem cover_axioms {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C) :
    Covers J (⊤ : Sieve X) ∧
    (∀ {Y : C} (f : Y ⟶ X) (S : Sieve X), Covers J S → Covers J (S.pullback f)) ∧
    (∀ S T : Sieve X, Covers J S →
      (∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → Covers J (T.pullback f)) → Covers J T) :=
  ⟨J.top_mem X, fun f _ => J.pullback_stable f, fun _ T h => J.transitive h T⟩

theorem matching_correspondence {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) :
    (∀ a : Matching S F, (matchingValues S F a).Compatible) ∧
    (∀ y : Presieve.FamilyOfElements F S.arrows, y.Compatible →
      ∃! a : Matching S F, matchingValues S F a = y) :=
  by
  constructor
  · intro a
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z g h hg
    exact congrArg (fun k : (S.functor ⋙ uliftFunctor.{w,v}).obj (op Y) ⟶
        (F ⋙ uliftFunctor.{v,w}).obj (op Z) => (k (ULift.up ⟨g, hg⟩)).down)
      (a.naturality h.op)
  · intro y hy
    let a : Matching S F := {
      app Y := ↾fun g => ULift.up (y g.down.val g.down.property)
      naturality := by
        intro Y Z h
        ext g
        exact congrArg ULift.up (hy.to_sieveCompatible g.down.val h.unop g.down.property)
    }
    refine ⟨a, rfl, ?_⟩
    intro b hb
    ext Y g
    obtain ⟨⟨g, hg⟩⟩ := g
    exact congrArg ULift.up (congrArg (fun z : Presieve.FamilyOfElements F S.arrows =>
      z g hg) hb)

theorem restriction_values {C : Type u} [Category.{v} C] {X : C} (S : Sieve X) (F : Cᵒᵖ ⥤ Type w) (t : F.obj (op X)) {Y : C} (g : Y ⟶ X) (hg : S g) :
    matchingValues S F (siteRestriction S F t) g hg = F.map g.op t :=
  rfl

theorem siteSeparated_iff {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : SiteSeparated J F ↔ Presieve.IsSeparated J F :=
  by
  constructor
  · intro h X S hS y t u ht hu
    apply h S hS
    ext Y g
    obtain ⟨⟨g, hg⟩⟩ := g
    exact congrArg ULift.up ((ht g hg).trans (hu g hg).symm)
  · intro h X S hS t u e
    apply (h S hS).ext
    intro Y g hg
    exact congrArg (fun a => matchingValues S F a g hg) e

theorem siteSheaf_iff {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : SiteSheaf J F ↔ Presheaf.IsSheaf J F :=
  by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h X S hS y hy
    obtain ⟨a, ha, uniq⟩ := (matching_correspondence S F).2 y hy
    obtain ⟨t, ht⟩ := (h S hS).2 a
    refine ⟨t, ?_, ?_⟩
    · rw [← ha, ← ht]
      intro Y g hg
      rfl
    · intro u hu
      apply (h S hS).1
      rw [ht]
      apply uniq
      funext Y g hg
      exact hu g hg
  · intro h X S hS
    refine ⟨(siteSeparated_iff J F).mpr h.isSeparated S hS, ?_⟩
    intro a
    obtain ⟨t, ht, _⟩ := h S hS _ ((matching_correspondence S F).1 a)
    refine ⟨t, ?_⟩
    ext Y g
    obtain ⟨⟨g, hg⟩⟩ := g
    exact congrArg ULift.up (ht g hg)

theorem opens_cover_iff (T : Type u) [TopologicalSpace T] (U : TopologicalSpace.Opens T) (S : Sieve U) :
    Covers (Opens.grothendieckTopology T) S ↔
      ∀ t ∈ U, ∃ (V : TopologicalSpace.Opens T) (i : V ⟶ U), S i ∧ t ∈ V :=
  Iff.rfl

end JointFoundations.FND08
