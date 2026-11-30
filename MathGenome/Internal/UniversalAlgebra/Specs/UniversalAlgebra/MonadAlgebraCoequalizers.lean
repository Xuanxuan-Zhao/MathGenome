import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- Every parallel pair of algebra maps has a coequalizer whose underlying
arrow is a regular epimorphism. -/
def exists_coequalizer_with_underlyingRegularEpi : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    ∀ {A B : T.Algebra} (f g : A ⟶ B),
      ∃ (Q : T.Algebra) (q : B ⟶ Q) (h : f ≫ q = g ≫ q),
        IsRegularEpi (T.forget.map q) ∧ Nonempty (IsColimit (Cofork.ofπ q h))

end Specs.UniversalAlgebra
