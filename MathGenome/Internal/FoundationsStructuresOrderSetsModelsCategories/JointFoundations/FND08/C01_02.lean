import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Categories
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_02

open CategoryTheory CategoryTheory.Functor
namespace JointFoundations.FND08

universe w v u v' u' v'' u''

abbrev Contravariant (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B] :=
  Functors (OppositeCategory A) B

theorem functor_laws :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
    (∀ X, F.map (𝟙 X) = 𝟙 (F.obj X)) ∧
    (∀ {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) = F.map f ≫ F.map g) := by
  intro A _ B _ F
  exact ⟨F.map_id, F.map_comp⟩

theorem identity_action :
  ∀ (A : Type u) [Category.{v} A],
    (∀ X, (𝟭 A).obj X = X) ∧ (∀ {X Y : A} (f : X ⟶ Y), (𝟭 A).map f = f) := by
  intro A _
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem composite_action :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E] (F : A ⥤ B) (L : B ⥤ E),
    (∀ X, (F ⋙ L).obj X = L.obj (F.obj X)) ∧
    (∀ {X Y : A} (f : X ⟶ Y), (F ⋙ L).map f = L.map (F.map f)) := by
  intro A _ B _ E _ F L
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem naturality_square :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {F G : A ⥤ B} (α : F ⟶ G) {X Y : A} (f : X ⟶ Y),
    α.app X ≫ G.map f = F.map f ≫ α.app Y := by
  intro A _ B _ F G α X Y f
  exact (α.naturality f).symm

theorem pointwise_operations :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B],
    (∀ (F : A ⥤ B) (X : A), (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H) (X : A),
      (α ≫ β).app X = α.app X ≫ β.app X) := by
  intro A _ B _
  exact ⟨NatTrans.id_app, fun α β X => rfl⟩

theorem componentwise_iso :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {F G : A ⥤ B} (α : F ⟶ G), IsIso α ↔ ∀ X, IsIso (α.app X) := by
  intro A _ B _ F G α
  exact NatTrans.isIso_iff_isIso_app α

theorem precomposition_laws :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {D : Type u''} [Category.{v''} D] (K : D ⥤ A),
    (∀ {F G : A ⥤ B} (α : F ⟶ G) (X : D), (whiskerLeft K α).app X = α.app (K.obj X)) ∧
    (∀ F : A ⥤ B, whiskerLeft K (𝟙 F) = 𝟙 (K ⋙ F)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H),
      whiskerLeft K (α ≫ β) = whiskerLeft K α ≫ whiskerLeft K β) := by
  intro A _ B _ D _ K
  exact ⟨fun α X => rfl, fun F => whiskerLeft_id' K, fun α β => whiskerLeft_comp K α β⟩

theorem postcomposition_laws :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E] (L : B ⥤ E),
    (∀ {F G : A ⥤ B} (α : F ⟶ G) (X : A), (whiskerRight α L).app X = L.map (α.app X)) ∧
    (∀ F : A ⥤ B, whiskerRight (𝟙 F) L = 𝟙 (F ⋙ L)) ∧
    (∀ {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H),
      whiskerRight (α ≫ β) L = whiskerRight α L ≫ whiskerRight β L) := by
  intro A _ B _ E _ L
  exact ⟨fun α X => rfl, fun F => whiskerRight_id' L, fun α β => whiskerRight_comp α β L⟩

theorem transformations_small :
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B],
    SmallAt.{w} A → LocallySmallAt.{w} B → ∀ F G : A ⥤ B,
    Function.Injective (fun α : F ⟶ G => α.app) ∧
    Small.{w} (∀ X : A, F.obj X ⟶ G.obj X) ∧ Small.{w} (Transformations F G) := by
  intro A _ B _ hA hB F G
  have inj : Function.Injective (fun α : F ⟶ G => α.app) :=
    fun _ _ h => NatTrans.ext' h
  have : Small.{w} A := hA.1
  have : ∀ X : A, Small.{w} (F.obj X ⟶ G.obj X) :=
    fun X => hB.hom_small (F.obj X) (G.obj X)
  have prodSmall : Small.{w} (∀ X : A, F.obj X ⟶ G.obj X) := by infer_instance
  exact ⟨inj, prodSmall, small_of_injective inj⟩

end JointFoundations.FND08
