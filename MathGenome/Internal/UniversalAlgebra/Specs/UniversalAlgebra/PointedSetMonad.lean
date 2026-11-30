import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Logic.Equiv.Option

/-! Specifications for the pointed-set part of F10. -/

namespace Specs.UniversalAlgebra.PointedSetMonad

open CategoryTheory

universe u

private abbrev pointedMonad : CategoryTheory.Monad (Type u) :=
  typeToPointedForgetAdjunction.toMonad

/-- The free carrier is a disjoint sum, with the new point on the right and the
unit including the original set on the left. The identification is natural in the set. -/
def FreeCarrier : Prop :=
  ∃ e : ∀ X : Type u, (typeToPointed.obj X : Type u) ≃ X ⊕ PUnit.{u + 1},
    (∀ X, e X (typeToPointed.obj X).point = Sum.inr PUnit.unit) ∧
    (∀ (X : Type u) (x : X), e X (pointedMonad.η.app X x) = Sum.inl x) ∧
    (∀ {X Y : Type u} (f : X → Y) (z : typeToPointed.obj X),
      e Y ((typeToPointed.map (TypeCat.ofHom f)).toFun z) = Sum.map f id (e X z))

/-- The natural bijection of the actual free–forgetful adjunction is restriction
to the original set and extension by sending the new point to the given point. -/
def FreeHomEquiv : Prop :=
  (∀ (X : Type u) (Y : Pointed.{u}) (g : typeToPointed.obj X ⟶ Y),
    (typeToPointedForgetAdjunction.homEquiv X Y g).hom.toFun = fun x => g.toFun (some x)) ∧
  (∀ (X : Type u) (Y : Pointed.{u}) (f : X → Y),
    ((typeToPointedForgetAdjunction.homEquiv X Y).symm (TypeCat.ofHom f)).toFun =
      fun z : Option X => z.elim Y.point f)

/-- The induced monad acts on functions by mapping the original elements and preserving
the new point. Its unit inserts an original element and its multiplication flattens,
identifying the inner and outer added points. -/
def MonadFormulas : Prop :=
  (∀ {X Y : Type u} (f : X → Y), (pointedMonad.map (TypeCat.ofHom f)).hom.toFun = Option.map f) ∧
  (∀ X : Type u, (pointedMonad.η.app X).hom.toFun = Option.some) ∧
  (∀ X : Type u, (pointedMonad.μ.app X).hom.toFun = @Option.join X)

/-- The monad induced by the adjunction agrees with the lawful Option monad
via the identity on each Option carrier. -/
def OptionMonad : Prop :=
  ∃ i : pointedMonad ≅ ofTypeMonad (Option : Type u → Type u),
    ∀ (X : Type u) (z : Option X), i.hom.app X z = z

/-- The two actual Eilenberg–Moore laws hold exactly for the extensions of the
identity that send the new point to a chosen element of the carrier. -/
def AlgebraAction : Prop :=
  ∀ (X : Type u) (a : pointedMonad.obj X ⟶ X),
    (pointedMonad.η.app X ≫ a = 𝟙 X ∧
      pointedMonad.μ.app X ≫ a = pointedMonad.map a ≫ a) ↔
      ∃! p : X, a.hom.toFun = fun z : Option X => z.elim p id

/-- The comparison functor makes each pointed type an algebra with the action
that fixes its original elements and evaluates the new point at its chosen point. -/
def AlgebraOfPoint : Prop :=
  ∀ (X : Type u) (p : X) (z : Option X),
    ((CategoryTheory.Monad.comparison typeToPointedForgetAdjunction).obj (Pointed.of p)).a z =
      z.elim p id

/-- An arbitrary function between the carriers of two actual Eilenberg–Moore
algebras is a homomorphism exactly when it preserves the recovered points. -/
def AlgebraHom : Prop :=
  ∀ (A B : CategoryTheory.Monad.Algebra pointedMonad.{u}) (f : A.A ⟶ B.A),
    (pointedMonad.map f ≫ B.a = A.a ≫ f) ↔ f (A.a none) = B.a none

/-- On an empty generating set the free carrier consists of the added point. -/
def EmptyFreeCarrier : Prop :=
  ∀ (X : Type u) [IsEmpty X] (z : typeToPointed.obj X), z = (typeToPointed.obj X).point

end Specs.UniversalAlgebra.PointedSetMonad
