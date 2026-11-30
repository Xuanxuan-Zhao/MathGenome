import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FreeMonadAlgebra

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The free extensions of the legs of the base cocone factor naturally through
a diagram of subalgebras, and these subalgebras have colimit `X`. -/
def HasFreeImagePresentation {C : Type u} [Category.{v} C] (T : Monad C)
    (X : T.Algebra) {J : Type w} [SmallCategory J] (P : J ⥤ C)
    (p : P ⟶ (Functor.const J).obj X.A) : Prop :=
  ∃ (I : J ⥤ T.Algebra) (e : P ⋙ T.free ⟶ I) (m : I ⟶ (Functor.const J).obj X),
    (∀ i, IsRegularEpi (T.forget.map (e.app i))) ∧
    (∀ i, Mono (T.forget.map (m.app i))) ∧
    (∀ i, Mono (m.app i)) ∧
    (∀ ⦃i j⦄ (f : i ⟶ j), Mono (I.map f)) ∧
    (∀ i, e.app i ≫ m.app i =
      (FreeMonadAlgebra.homEquivValue T (P.obj i) X).symm (p.app i)) ∧
    Nonempty (IsColimit (Cocone.mk X m))

/-- Taking the regular images of the free extensions works for any small
filtered colimit presentation of the underlying object. -/
def hasFreeImagePresentation_of_isColimit : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃A B : C⦄ (f : A ⟶ B), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ (X : T.Algebra) {J : Type w} [SmallCategory J] [IsFiltered J]
      (P : J ⥤ C) (p : P ⟶ (Functor.const J).obj X.A),
      IsColimit (Cocone.mk X.A p) → HasFreeImagePresentation T X P p

/-- Every algebra is a small filtered colimit of subalgebras that are
underlying regular quotients of free algebras on finitely presentable objects. -/
def exists_filtered_freeImagePresentation : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃A B : C⦄ (f : A ⟶ B), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ X : T.Algebra,
      ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J)
        (P : J ⥤ C) (p : P ⟶ (Functor.const J).obj X.A),
        (∀ i, IsFinitelyPresentable.{w} (P.obj i)) ∧
        Nonempty (IsColimit (Cocone.mk X.A p)) ∧
        HasFreeImagePresentation T X P p

end Specs.UniversalAlgebra
