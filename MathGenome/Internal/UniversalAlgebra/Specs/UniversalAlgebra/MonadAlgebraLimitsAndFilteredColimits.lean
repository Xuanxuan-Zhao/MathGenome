import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Finite

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The forgetful functor of a monad creates small limits. -/
def forget_createsLimitsOfSize : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C),
    Nonempty (CreatesLimitsOfSize.{w, w} T.forget)

/-- The algebra category over a locally finitely presentable base has small limits. -/
def hasLimitsOfSize_monadAlgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C), HasLimitsOfSize.{w, w} (Monad.Algebra T)

/-- The forgetful functor creates colimits of every small filtered shape
when the monad preserves small filtered colimits. -/
def forget_createsFilteredColimitsOfShape : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C)
    [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (J : Type w) [SmallCategory J] [IsFiltered J],
    Nonempty (CreatesColimitsOfShape J T.forget)

/-- The algebra category has small filtered colimits when the base is locally
finitely presentable and the monad preserves those colimits. -/
def hasFilteredColimitsOfSize_monadAlgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    HasFilteredColimitsOfSize.{w, w} (Monad.Algebra T)

/-- The small filtered colimits of algebras are preserved by the forgetful functor. -/
def forget_preservesFilteredColimitsOfSize : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    PreservesFilteredColimitsOfSize.{w, w} T.forget

/-- A kernel pair of algebra maps gives a kernel pair in the base category. -/
def forget_map_isKernelPair : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C) {R A B : Monad.Algebra T} (f : A ⟶ B) (r s : R ⟶ A),
    IsKernelPair f r s →
      IsKernelPair (T.forget.map f) (T.forget.map r) (T.forget.map s)

/-- The free algebra on a finitely presentable object is finitely presentable
when the base is locally finitely presentable and the monad is finitary. -/
def isFinitelyPresentable_freeObj : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (P : C) [IsFinitelyPresentable.{w} P], IsFinitelyPresentable.{w} (T.free.obj P)

end Specs.UniversalAlgebra
