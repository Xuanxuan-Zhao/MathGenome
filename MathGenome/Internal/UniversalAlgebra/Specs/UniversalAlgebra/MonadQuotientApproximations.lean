import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A filtered colimit presentation of a quotient by the coequalizers of the
restrictions of its kernel pair to the free algebras on the given base stages. -/
structure MonadQuotientApproximation
    {C : Type u} [Category.{v} C] {T : Monad C}
    {P : C} {B R : T.Algebra} (q : T.free.obj P ⟶ B)
    (r s : R ⟶ T.free.obj P) {J : Type w} [SmallCategory J]
    (relations : ColimitPresentation J (T.forget.obj R)) where
  presentation : ColimitPresentation J B
  quotient : (Functor.const J).obj (T.free.obj P) ⟶ presentation.diag
  condition (j : J) :
    ((T.adj.homEquiv (relations.diag.obj j) R).symm (relations.ι.app j) ≫ r) ≫
        quotient.app j =
      ((T.adj.homEquiv (relations.diag.obj j) R).symm (relations.ι.app j) ≫ s) ≫
        quotient.app j
  isCoequalizer (j : J) :
    IsColimit (Cofork.ofπ (quotient.app j) (condition j))
  regularEpi_quotient (j : J) : IsRegularEpi (T.forget.map (quotient.app j))
  quotient_comp_ι (j : J) : quotient.app j ≫ presentation.ι.app j = q
  epi_map {i j : J} (f : i ⟶ j) : Epi (presentation.diag.map f)
  finitelyPresentable (j : J) : IsFinitelyPresentable.{w} (presentation.diag.obj j)

end UniversalAlgebra

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits _root_.UniversalAlgebra

universe w v u

/-- The construction works over any small filtered presentation of the
underlying kernel pair by finitely presentable base objects. -/
def hasMonadQuotientApproximation : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization
      (MorphismProperty.regularEpi C) (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ {P : C} [IsFinitelyPresentable.{w} P] {B R : T.Algebra}
      (q : T.free.obj P ⟶ B) (r s : R ⟶ T.free.obj P),
      IsRegularEpi (T.forget.map q) → IsKernelPair q r s →
      ∀ {J : Type w} [SmallCategory J] [IsFiltered J]
        (relations : ColimitPresentation J (T.forget.obj R)),
        (∀ j, IsFinitelyPresentable.{w} (relations.diag.obj j)) →
        Nonempty (MonadQuotientApproximation q r s relations)

/-- The required small filtered presentation of the underlying kernel pair
can always be chosen in the locally finitely presentable base. -/
def existsMonadQuotientApproximation : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization
      (MorphismProperty.regularEpi C) (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ {P : C} [IsFinitelyPresentable.{w} P] {B R : T.Algebra}
      (q : T.free.obj P ⟶ B) (r s : R ⟶ T.free.obj P),
      IsRegularEpi (T.forget.map q) → IsKernelPair q r s →
      ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J)
        (relations : ColimitPresentation J (T.forget.obj R)),
        (∀ j, IsFinitelyPresentable.{w} (relations.diag.obj j)) ∧
          Nonempty (MonadQuotientApproximation q r s relations)

end Specs.UniversalAlgebra
