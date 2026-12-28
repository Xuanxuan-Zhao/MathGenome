import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Comma.Over.Basic

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08

universe v₁ v₂ v₃ u₁ u₂ u₃

def commaCoordinates : Prop :=
  ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (P : A ⥤ C) (Q : B ⥤ C),
    (∀ X : Comma P Q, Comma.mk X.left X.right X.hom = X ∧
      (Comma.fst P Q).obj X = X.left ∧ (Comma.snd P Q).obj X = X.right ∧
      (𝟙 X : CommaMorphism X X).left = 𝟙 X.left ∧ (𝟙 X : CommaMorphism X X).right = 𝟙 X.right) ∧
    (∀ (X Y : Comma P Q) (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right),
      (X.hom ≫ Q.map g = P.map f ≫ Y.hom) ↔
        ∃! s : X ⟶ Y, s.left = f ∧ s.right = g) ∧
    (∀ (X Y : Comma P Q) (s : X ⟶ Y),
      (Comma.fst P Q).map s = s.left ∧ (Comma.snd P Q).map s = s.right) ∧
    (∀ (X Y Z : Comma P Q) (s : X ⟶ Y) (t : Y ⟶ Z),
      (s ≫ t).left = s.left ≫ t.left ∧ (s ≫ t).right = s.right ≫ t.right)

def sliceTriangles : Prop :=
  ∀ {C : Type u₃} [Category.{v₃} C] (c : C),
    Over c = Comma (𝟭 C) (Functor.fromPUnit.{0} c) ∧
    (∀ X : Over c, Over.mk X.hom = X) ∧
    (∀ X Y : Over c, ∃ e : (X ⟶ Y) ≃ {f : X.left ⟶ Y.left // f ≫ Y.hom = X.hom},
      (∀ s, (e s).val = s.left) ∧ (∀ f, e.symm f = Over.homMk f.val f.property))

def cosliceTriangles : Prop :=
  ∀ {C : Type u₃} [Category.{v₃} C] (c : C),
    Under c = Comma (Functor.fromPUnit.{0} c) (𝟭 C) ∧
    (∀ X : Under c, Under.mk X.hom = X) ∧
    (∀ X Y : Under c, ∃ e : (X ⟶ Y) ≃ {f : X.right ⟶ Y.right // X.hom ≫ f = Y.hom},
      (∀ s, (e s).val = s.right) ∧ (∀ f, e.symm f = Under.homMk f.val f.property))

def commaReversal : Prop :=
  ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (P : A ⥤ C) (Q : B ⥤ C),
    let F : (Comma P Q)ᵒᵖ ⥤ Comma Q.op P.op := (Comma.opFunctor P Q).leftOp
    let G := Comma.unopFunctor Q P
    (∀ X : Comma P Q, F.obj (op X) = ⟨op X.right, op X.left, X.hom.op⟩) ∧
    (∀ (X Y : Comma P Q) (s : X ⟶ Y),
      (F.map s.op).left = s.right.op ∧ (F.map s.op).right = s.left.op) ∧
    F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _

end Specs.JointFoundations.FND08
