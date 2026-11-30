import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A chosen underlying regular epi–mono factorization lifts on its given
intermediate object. The two compatibility equations make its legs algebra maps. -/
def lift_regularEpi_mono_factorization : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    ∀ {A B : T.Algebra} (f : A ⟶ B) {I : C}
      (e : A.A ⟶ I) (m : I ⟶ B.A), IsRegularEpi e → Mono m → e ≫ m = f.f →
      ∃ c : T.obj I ⟶ I,
        T.η.app I ≫ c = 𝟙 I ∧
        T.μ.app I ≫ c = T.map c ≫ c ∧
        T.map e ≫ c = A.a ≫ e ∧
        T.map m ≫ B.a = c ≫ m

/-- Every algebra arrow factors as an underlying regular epi followed by an
underlying mono. -/
def hasFactorization_monadAlgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    MorphismProperty.HasFactorization
      ((MorphismProperty.regularEpi C).inverseImage T.forget)
      ((MorphismProperty.monomorphisms C).inverseImage T.forget)

/-- An algebra map with underlying regular epi is a coequalizer of every
kernel pair of that map in the algebra category. -/
def isColimit_kernelPair_of_underlyingRegularEpi : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    ∀ {R A B : T.Algebra} (e : A ⟶ B) (r s : R ⟶ A)
      (k : IsKernelPair e r s), IsRegularEpi (T.forget.map e) →
      Nonempty (IsColimit (Cofork.ofπ e k.w))

/-- The forgetful functor preserves monos under the regular image hypotheses. -/
def forget_preservesMonomorphisms : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    T.forget.PreservesMonomorphisms

/-- The forgetful functor reflects monos for any monad. -/
def forget_reflectsMonomorphisms : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C), T.forget.ReflectsMonomorphisms

end Specs.UniversalAlgebra
