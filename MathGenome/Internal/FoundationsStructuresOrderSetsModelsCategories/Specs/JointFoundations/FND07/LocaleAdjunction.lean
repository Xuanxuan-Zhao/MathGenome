import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PointTopology
import Mathlib.CategoryTheory.Adjunction.Basic

open CategoryTheory TopologicalSpace
universe u
namespace Specs.JointFoundations.FND07.LocaleAdjunction
open Frames PointTopology
attribute [local instance] pointTopology

def ptType := Locale.{u} ⥤ TopCat.{u}

/-- A locale arrow pulls each truth-valued point back along its frame map. -/
noncomputable def pt : Locale.{u} ⥤ TopCat.{u} where
  obj L := TopCat.of (Point L)
  map {L M} f := TopCat.ofHom (X := Point L) (Y := Point M)
    ⟨fun p => p.comp f.unop.hom, by
      apply continuous_generateFrom_iff.mpr
      rintro _ ⟨a, rfl⟩
      exact GenerateOpen.basic _ ⟨f.unop.hom a, rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def pointAction : Prop :=
  ∀ {L M : Locale.{u}} (f : L ⟶ M) (p : Point L) (a : M),
    (id (α := Point M) (pt.map f p)) a ↔ p (f.unop.hom a)

def spaceLocaleAdjunction : Prop :=
  ∃ A : omega.{u} ⊣ pt,
    (∀ (X : TopCat.{u}) (L : Locale.{u}) (g : omega.obj X ⟶ L) (x : X) (a : L),
      (id (α := Point L) (A.homEquiv X L g x)) a ↔ x ∈ (id (α := Opens X) (g.unop.hom a))) ∧
    (∀ (X : TopCat.{u}) (L : Locale.{u}) (f : X ⟶ pt.obj L) (a : L),
      (((A.homEquiv X L).symm f).unop.hom a : Opens X).carrier =
        f ⁻¹' sigma a) ∧
    (∀ (X : TopCat.{u}) (x : X) (U : Opens X),
      (id (α := Point (Opens X)) (A.unit.app X x)) U ↔ x ∈ U) ∧
    (∀ (L : Locale.{u}) (a : L),
      ((A.counit.app L).unop.hom a : Opens (Point L)).carrier = sigma a)

end Specs.JointFoundations.FND07.LocaleAdjunction
