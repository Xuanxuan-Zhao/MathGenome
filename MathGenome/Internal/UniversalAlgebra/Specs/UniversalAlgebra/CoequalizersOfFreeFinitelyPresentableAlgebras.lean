import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- B11, (3) implies (1). Every coequalizer of a pair between free algebras
on finitely presentable base objects is finitely presentable in the algebra category. -/
def isFinitelyPresentable_of_isCoequalizer_freeObj : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization
      (MorphismProperty.regularEpi C) (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (_preservesRegularEpis : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      IsRegularEpi f → IsRegularEpi (T.toFunctor.map f))
    {P Q : C} [IsFinitelyPresentable.{w} P] [IsFinitelyPresentable.{w} Q]
    {r s : T.free.obj Q ⟶ T.free.obj P} (c : Cofork r s),
    IsColimit c → IsFinitelyPresentable.{w} c.pt

end Specs.UniversalAlgebra
