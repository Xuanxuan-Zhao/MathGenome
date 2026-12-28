import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FreeAlgebras
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Equivalence

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe u v w z

def kleisli_adjunction : Prop :=
  ∀ {A : Type u} [Category.{v} A] (T : CategoryTheory.Monad A),
    (∀ X : Kleisli T, (𝟙 X : X ⟶ X).of = T.η.app X.of) ∧
    (∀ (X Y Z : Kleisli T) (f : X ⟶ Y) (g : Y ⟶ Z),
      (f ≫ g).of = f.of ≫ T.map g.of ≫ T.μ.app Z.of) ∧
    (∀ X, (Kleisli.Adjunction.toKleisli T |>.obj X).of = X) ∧
    (∀ (X Y : A) (f : X ⟶ Y), ((Kleisli.Adjunction.toKleisli T).map f).of = f ≫ T.η.app Y) ∧
    (∀ X, (Kleisli.Adjunction.fromKleisli T).obj X = T.obj X.of) ∧
    (∀ (X Y : Kleisli T) (f : X ⟶ Y),
      (Kleisli.Adjunction.fromKleisli T).map f = T.map f.of ≫ T.μ.app Y.of) ∧
    (∀ (X : A) (Y : Kleisli T) (f : (Kleisli.Adjunction.toKleisli T).obj X ⟶ Y),
      (Kleisli.Adjunction.adj T).homEquiv X Y f = f.of) ∧
    (Kleisli.Adjunction.adj T).toMonad = T

def kleisli_comparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    ∃ J : Kleisli a.toMonad ⥤ B, J.Full ∧ J.Faithful ∧
      (∀ X, J.obj X = F.obj X.of) ∧
      (∀ (X Y : Kleisli a.toMonad) (f : X ⟶ Y),
        HEq (J.map f) (F.map f.of ≫ a.counit.app (F.obj Y.of))) ∧
      ∃ E : Kleisli a.toMonad ≌ F.EssImageSubcategory, E.functor ⋙ F.essImage.ι = J

def kleisli_free_equivalence : Prop :=
  ∀ {A : Type u} [Category.{v} A] (T : CategoryTheory.Monad A),
    Nonempty (Kleisli T ≌ T.free.EssImageSubcategory)

end Specs.JointFoundations.FND08
