import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Whiskering

open CategoryTheory CategoryTheory.Functor
namespace Specs.JointFoundations.FND08

universe w v u v' u' v'' u''

def ContravariantType :=
  ∀ (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B],
    Type (max u v u' v')

abbrev Contravariant (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B] :=
  Functors (OppositeCategory A) B

def functor_laws : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
    (∀ X, F.map (𝟙 X) = 𝟙 (F.obj X)) ∧
    (∀ {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) = F.map f ≫ F.map g)

def identity_action : Prop :=
  ∀ (A : Type u) [Category.{v} A],
    (∀ X, (𝟭 A).obj X = X) ∧ (∀ {X Y : A} (f : X ⟶ Y), (𝟭 A).map f = f)

def composite_action : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E] (F : A ⥤ B) (L : B ⥤ E),
    (∀ X, (F ⋙ L).obj X = L.obj (F.obj X)) ∧
    (∀ {X Y : A} (f : X ⟶ Y), (F ⋙ L).map f = L.map (F.map f))

def naturality_square : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {F G : A ⥤ B} (α : F ⟶ G) {X Y : A} (f : X ⟶ Y),
    α.app X ≫ G.map f = F.map f ≫ α.app Y

-- The category instance on A ⥤ B has natural transformations as arrows.
def pointwise_operations : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B],
    (∀ (F : A ⥤ B) (X : A), (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H) (X : A),
      (α ≫ β).app X = α.app X ≫ β.app X)

def componentwise_iso : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {F G : A ⥤ B} (α : F ⟶ G), IsIso α ↔ ∀ X, IsIso (α.app X)

def precomposition_laws : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {D : Type u''} [Category.{v''} D] (K : D ⥤ A),
    (∀ {F G : A ⥤ B} (α : F ⟶ G) (X : D), (whiskerLeft K α).app X = α.app (K.obj X)) ∧
    (∀ F : A ⥤ B, whiskerLeft K (𝟙 F) = 𝟙 (K ⋙ F)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H),
      whiskerLeft K (α ≫ β) = whiskerLeft K α ≫ whiskerLeft K β)

def postcomposition_laws : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E] (L : B ⥤ E),
    (∀ {F G : A ⥤ B} (α : F ⟶ G) (X : A), (whiskerRight α L).app X = L.map (α.app X)) ∧
    (∀ F : A ⥤ B, whiskerRight (𝟙 F) L = 𝟙 (F ⋙ L)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H),
      whiskerRight (α ≫ β) L = whiskerRight α L ≫ whiskerRight β L)

def transformations_small : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B],
    SmallAt.{w} A → LocallySmallAt.{w} B → ∀ F G : A ⥤ B,
    Function.Injective (fun α : F ⟶ G => α.app) ∧
    Small.{w} (∀ X : A, F.obj X ⟶ G.obj X) ∧ Small.{w} (Transformations F G)

end Specs.JointFoundations.FND08
