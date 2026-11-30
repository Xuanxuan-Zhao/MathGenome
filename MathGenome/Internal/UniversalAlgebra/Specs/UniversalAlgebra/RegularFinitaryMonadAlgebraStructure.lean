import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The limit, colimit and regular image properties of the algebra category in S04.
The universe `w` is the small diagram universe for the locally finitely presentable base. -/
structure RegularFinitaryMonadAlgebraStructure {C : Type u} [Category.{v} C]
    (T : Monad C) : Prop where
  createsLimits : Nonempty (CreatesLimitsOfSize.{w, w} T.forget)
  hasLimits : HasLimitsOfSize.{w, w} T.Algebra
  createsFilteredColimits (J : Type w) [SmallCategory J] [IsFiltered J] :
    Nonempty (CreatesColimitsOfShape J T.forget)
  hasFilteredColimits : HasFilteredColimitsOfSize.{w, w} T.Algebra
  preservesFilteredColimits : PreservesFilteredColimitsOfSize.{w, w} T.forget
  isFinitelyPresentableFree (P : C) [IsFinitelyPresentable.{w} P] :
    IsFinitelyPresentable.{w} (T.free.obj P)
  liftFactorization {A B : T.Algebra} (f : A ⟶ B) {I : C}
      (e : A.A ⟶ I) (m : I ⟶ B.A) :
    IsRegularEpi e → Mono m → e ≫ m = T.forget.map f →
      ∃ c : T.obj I ⟶ I,
        T.η.app I ≫ c = 𝟙 I ∧
        T.μ.app I ≫ c = T.map c ≫ c ∧
        T.map e ≫ c = A.a ≫ e ∧
        T.map m ≫ B.a = c ≫ m
  hasFactorization : MorphismProperty.HasFactorization
    ((MorphismProperty.regularEpi C).inverseImage T.forget)
    ((MorphismProperty.monomorphisms C).inverseImage T.forget)
  mapIsKernelPair {R A B : T.Algebra} (f : A ⟶ B) (r s : R ⟶ A) :
    IsKernelPair f r s → IsKernelPair (T.forget.map f) (T.forget.map r) (T.forget.map s)
  isColimitKernelPair {R A B : T.Algebra} (q : A ⟶ B) (r s : R ⟶ A)
      (k : IsKernelPair q r s) :
    IsRegularEpi (T.forget.map q) → Nonempty (IsColimit (Cofork.ofπ q k.w))
  preservesMonomorphisms : T.forget.PreservesMonomorphisms
  reflectsMonomorphisms : T.forget.ReflectsMonomorphisms
  existsCoequalizer {A B : T.Algebra} (f g : A ⟶ B) :
    ∃ (Q : T.Algebra) (q : B ⟶ Q) (h : f ≫ q = g ≫ q),
      IsRegularEpi (T.forget.map q) ∧ Nonempty (IsColimit (Cofork.ofπ q h))

/-- Auxiliary Result S04 under a single set of hypotheses. -/
def regularFinitaryMonadAlgebraStructure : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) →
      RegularFinitaryMonadAlgebraStructure.{w, v, u} T

end Specs.UniversalAlgebra
