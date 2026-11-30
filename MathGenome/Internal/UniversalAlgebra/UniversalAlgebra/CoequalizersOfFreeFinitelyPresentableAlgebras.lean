import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.CoequalizersOfFreeFinitelyPresentableAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Presentable.Limits

/-! Condition (3) implies condition (1) of Result B11. -/

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A coequalizer of a parallel pair between free algebras on finitely
presentable objects is finitely presentable. -/
theorem isFinitelyPresentable_of_isCoequalizer_freeObj
    {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization
      (MorphismProperty.regularEpi C) (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (_preservesRegularEpis : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      IsRegularEpi f → IsRegularEpi (T.toFunctor.map f))
    {P Q : C} [IsFinitelyPresentable.{w} P] [IsFinitelyPresentable.{w} Q]
    {r s : T.free.obj Q ⟶ T.free.obj P} (c : Cofork r s)
    (hc : IsColimit c) : IsFinitelyPresentable.{w} c.pt := by
  let : LocallySmall.{w} (Monad.Algebra T) := locallySmall_of_faithful T.forget
  have (j : WalkingParallelPair) : IsFinitelyPresentable.{w} ((parallelPair r s).obj j) := by
    cases j with
    | zero => exact isFinitelyPresentable_freeObj.{w, v, u} T Q
    | one => exact isFinitelyPresentable_freeObj.{w, v, u} T P
  -- The hom functor of the coequalizer is the pointwise equalizer of the
  -- two maps of hom functors. Filtered colimits of types commute with it.
  exact isCardinalPresentable_of_isColimit c hc Cardinal.aleph0.{w}
    ((hasCardinalLT_aleph0_iff (Arrow WalkingParallelPair)).2 inferInstance)

end UniversalAlgebra
