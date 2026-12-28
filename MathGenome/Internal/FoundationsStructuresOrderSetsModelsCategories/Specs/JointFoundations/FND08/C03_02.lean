import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08
universe u v w z i j

-- Equality of dependent pairs fixes both the chosen object and the arrow.
def leftFromUniversal : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    (U : B ⥤ A) (L : A → B) (η : ∀ X, X ⟶ U.obj (L X)),
    (∀ X Y (g : X ⟶ U.obj Y), ∃! f : L X ⟶ Y, η X ≫ U.map f = g) →
    ∃ (F : A ⥤ B) (a : F ⊣ U), ∀ X,
      (⟨F.obj X, a.unit.app X⟩ : Σ Y, X ⟶ U.obj Y) = ⟨L X, η X⟩

def rightFromUniversal : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    (F : A ⥤ B) (R : B → A) (ε : ∀ Y, F.obj (R Y) ⟶ Y),
    (∀ X Y (g : F.obj X ⟶ Y), ∃! f : X ⟶ R Y, F.map f ≫ ε Y = g) →
    ∃ (U : B ⥤ A) (a : F ⊣ U), ∀ Y,
      (⟨U.obj Y, a.counit.app Y⟩ : Σ X, F.obj X ⟶ Y) = ⟨R Y, ε Y⟩

def universalOfAdjunction : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X Y (g : X ⟶ U.obj Y), ∃! f : F.obj X ⟶ Y, a.unit.app X ≫ U.map f = g) ∧
    (∀ X Y (g : F.obj X ⟶ Y), ∃! f : X ⟶ U.obj Y, F.map f ≫ a.counit.app Y = g)

def adjointMapsDetermined : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X X' (f : X ⟶ X') (g : F.obj X ⟶ F.obj X'),
      a.unit.app X ≫ U.map g = f ≫ a.unit.app X' ↔ g = F.map f) ∧
    (∀ Y Y' (f : Y ⟶ Y') (g : U.obj Y ⟶ U.obj Y'),
      F.map g ≫ a.counit.app Y' = a.counit.app Y ≫ f ↔ g = U.map f)

def adjointComparisons : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ (F' : A ⥤ B) (b : F' ⊣ U), ∃ e : F ≅ F', ∀ X,
      a.unit.app X ≫ U.map (e.hom.app X) = b.unit.app X) ∧
    (∀ (U' : B ⥤ A) (b : F ⊣ U'), ∃ e : U ≅ U', ∀ Y,
      F.map (e.hom.app Y) ≫ b.counit.app Y = a.counit.app Y)

def adjointPreservation : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A}, (F ⊣ U) → ∀ {J : Type i} [Category.{j} J],
    (∀ D : J ⥤ B, PreservesDiagramLimit D U) ∧
    (∀ D : J ⥤ A, PreservesDiagramColimit D F)

end Specs.JointFoundations.FND08
