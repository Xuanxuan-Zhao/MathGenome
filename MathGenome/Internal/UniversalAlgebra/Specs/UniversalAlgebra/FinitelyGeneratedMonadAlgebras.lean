import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

def IsFinitelyGeneratedType :=
  ∀ {C : Type u} [Category.{v} C], C → Prop

/-- An object is finitely generated if its hom functor preserves small
filtered colimits of diagrams whose transition maps are monomorphisms. -/
def IsFinitelyGeneratedValue {C : Type u} [Category.{v} C] (X : C) : Prop :=
  ∀ {J : Type w} [SmallCategory J] [IsFiltered J] (D : J ⥤ C),
    (∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (D.map f)) →
    PreservesColimit D (coyoneda.obj (op X))

/-- For a regular finitary monad on a locally finitely presentable base,
finite generation of an algebra is equivalent to admitting an underlying
regular epimorphism from a free algebra on a finitely presentable base object. -/
def isFinitelyGenerated_iff_exists_regularEpi_from_freeObj : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃A B : C⦄ (f : A ⟶ B), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ X : T.Algebra,
      IsFinitelyGeneratedValue.{w} X ↔
        ∃ (P : C) (_ : IsFinitelyPresentable.{w} P) (q : T.free.obj P ⟶ X),
          IsRegularEpi (T.forget.map q)

end Specs.UniversalAlgebra
