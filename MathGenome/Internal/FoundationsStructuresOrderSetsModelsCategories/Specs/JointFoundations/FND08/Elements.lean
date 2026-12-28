import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Elements

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08

universe w v u
variable {C : Type u} [Category.{v} C]

def ElementsType := ∀ {C : Type u} [Category.{v} C] (_ : Presheaves.{w} C), Type (max u w)

/-- Reverse the arrows of the covariant construction over the opposite base. -/
abbrev Elements (P : Presheaves.{w} C) := P.Elementsᵒᵖ

def elementsCategoryType :=
  ∀ {C : Type u} [Category.{v} C] (P : Presheaves.{w} C), Category.{v} (Elements P)

abbrev elementsCategory (P : Presheaves.{w} C) : Category.{v} (Elements P) := inferInstance

def elementType :=
  ∀ {C : Type u} [Category.{v} C] (P : Presheaves.{w} C) (A : C), P.obj (op A) → Elements P

abbrev element (P : Presheaves.{w} C) (A : C) (x : P.obj (op A)) : Elements P :=
  op (P.elementsMk (op A) x)

def elementHomType :=
  ∀ {C : Type u} [Category.{v} C] (P : Presheaves.{w} C) {A B : C}
    {x : P.obj (op A)} {y : P.obj (op B)} (f : A ⟶ B),
    P.map f.op y = x → (element P A x ⟶ element P B y)

abbrev elementHom (P : Presheaves.{w} C) {A B : C}
    {x : P.obj (op A)} {y : P.obj (op B)} (f : A ⟶ B)
    (h : P.map f.op y = x) : element P A x ⟶ element P B y :=
  Quiver.Hom.op (Functor.Elements.homMk f.op h)

def elementsProjectionType :=
  ∀ {C : Type u} [Category.{v} C] (P : Presheaves.{w} C), Elements P ⥤ C

abbrev elementsProjection (P : Presheaves.{w} C) : Elements P ⥤ C :=
  (Functor.Elements.π P).leftOp

end Specs.JointFoundations.FND08
