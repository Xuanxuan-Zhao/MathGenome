import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_06

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe u v w z

-- Monad.Algebra and its Hom bundle precisely the displayed data and equations.
def algebra_category_laws : Prop :=
  ∀ {A : Type u} [Category.{v} A] (T : CategoryTheory.Monad A),
    (∀ X : T.Algebra, T.η.app X.A ≫ X.a = 𝟙 X.A ∧
      T.μ.app X.A ≫ X.a = T.map X.a ≫ X.a ∧ T.forget.obj X = X.A) ∧
    (∀ (X Y : T.Algebra) (h : X ⟶ Y),
      X.a ≫ h.f = T.map h.f ≫ Y.a ∧ T.forget.map h = h.f) ∧
    (∀ X : T.Algebra, (𝟙 X : X ⟶ X).f = 𝟙 X.A) ∧
    (∀ (X Y Z : T.Algebra) (h : X ⟶ Y) (k : Y ⟶ Z), (h ≫ k).f = h.f ≫ k.f)

def free_algebra_adjunction : Prop :=
  ∀ {A : Type u} [Category.{v} A] (T : CategoryTheory.Monad A),
    (∀ X, (T.free.obj X).A = T.obj X ∧ (T.free.obj X).a = T.μ.app X) ∧
    (∀ (X Y : A) (f : X ⟶ Y), (T.free.map f).f = T.map f) ∧
    (∀ (X : A) (Y : T.Algebra) (h : T.free.obj X ⟶ Y),
      T.adj.homEquiv X Y h = T.η.app X ≫ h.f) ∧
    (∀ (X : A) (Y : T.Algebra) (f : X ⟶ Y.A),
      ((T.adj.homEquiv X Y).symm f).f = T.map f ≫ Y.a) ∧
    (∀ Y : T.Algebra, (T.adj.counit.app Y).f = Y.a) ∧
    T.adj.toMonad = T

def algebra_comparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ Y : B, (Monad.comparison a |>.obj Y).A = U.obj Y ∧
      (Monad.comparison a |>.obj Y).a = U.map (a.counit.app Y)) ∧
    (∀ (X Y : B) (h : X ⟶ Y), ((Monad.comparison a).map h).f = U.map h) ∧
    F ⋙ Monad.comparison a = a.toMonad.free

end Specs.JointFoundations.FND08
