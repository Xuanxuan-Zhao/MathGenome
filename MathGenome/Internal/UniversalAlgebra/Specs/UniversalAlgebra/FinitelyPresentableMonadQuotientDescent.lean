import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitelyGeneratedMonadAlgebras

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A finitely presentable algebra is a regular quotient of a free algebra
on a finitely presentable base object, and the coequalizer of its kernel pair
is already the coequalizer of the restrictions to a finitely generated subalgebra. -/
def exists_finitelyGenerated_kernelPair_subalgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ (B : T.Algebra) [IsFinitelyPresentable.{w} B],
      ∃ (P : C) (_ : IsFinitelyPresentable.{w} P) (q : T.free.obj P ⟶ B),
        IsRegularEpi (T.forget.map q) ∧
          ∃ (R : T.Algebra) (r s : R ⟶ T.free.obj P) (_ : IsKernelPair q r s)
            (R₀ : T.Algebra) (m : R₀ ⟶ R),
            Mono m ∧ IsFinitelyGeneratedValue.{w} R₀ ∧
              ∃ h : (m ≫ r) ≫ q = (m ≫ s) ≫ q,
                Nonempty (IsColimit (Cofork.ofπ q h))

end Specs.UniversalAlgebra
