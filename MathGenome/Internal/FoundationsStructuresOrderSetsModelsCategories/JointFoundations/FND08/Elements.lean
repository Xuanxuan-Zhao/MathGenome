import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Categories
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Elements

open CategoryTheory Opposite
namespace JointFoundations.FND08

universe w v u
variable {C : Type u} [Category.{v} C] (P : Presheaves.{w} C)

/-- The arrow over f : A ⟶ B is opposite to the arrow over f.op from y to x. -/
abbrev Elements := P.Elementsᵒᵖ

abbrev elementsCategory : Category.{v} (Elements P) := inferInstance

abbrev element (A : C) (x : P.obj (op A)) : Elements P :=
  op (P.elementsMk (op A) x)

abbrev elementHom {A B : C} {x : P.obj (op A)} {y : P.obj (op B)}
    (f : A ⟶ B) (h : P.map f.op y = x) : element P A x ⟶ element P B y :=
  Quiver.Hom.op (Functor.Elements.homMk f.op h)

abbrev elementsProjection : Elements P ⥤ C := (Functor.Elements.π P).leftOp

@[simp] theorem elementsProjection_obj (A : C) (x : P.obj (op A)) :
    (elementsProjection P).obj (element P A x) = A := rfl

@[simp] theorem elementsProjection_map {A B : C} {x : P.obj (op A)} {y : P.obj (op B)}
    (f : A ⟶ B) (h : P.map f.op y = x) :
    (elementsProjection P).map (elementHom P f h) = f := rfl

theorem element_condition {X Y : Elements P} (f : X ⟶ Y) :
    P.map ((elementsProjection P).map f).op Y.unop.val = X.unop.val :=
  f.unop.map_val

theorem elementHom_ext {X Y : Elements P} {f g : X ⟶ Y}
    (h : (elementsProjection P).map f = (elementsProjection P).map g) : f = g := by
  have e : f.unop = g.unop := Functor.Elements.hom_ext (congrArg Quiver.Hom.op h)
  exact congrArg Quiver.Hom.op e

end JointFoundations.FND08
