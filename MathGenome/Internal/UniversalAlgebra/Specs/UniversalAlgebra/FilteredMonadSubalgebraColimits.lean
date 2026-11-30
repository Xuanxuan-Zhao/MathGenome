import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- Each colimit injection of a small filtered diagram of monad algebras
whose transition maps are monomorphisms is monic. -/
def mono_ι_of_isColimit_filtered_monadAlgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    ∀ {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ T.Algebra}
      {c : Cocone D}, IsColimit c →
      (∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (D.map f)) →
      ∀ j : J, Mono (c.ι.app j)

/-- A cocone of monomorphisms on a small filtered diagram of monad algebras
induces a monomorphism from its colimit. -/
def mono_desc_of_isColimit_filtered_monadAlgebra : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (g : X ⟶ Y), IsRegularEpi g → IsRegularEpi (T.map g)) →
    ∀ {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ T.Algebra}
      {c : Cocone D} (hc : IsColimit c) (d : Cocone D),
      (∀ j : J, Mono (d.ι.app j)) → Mono (hc.desc d)

end Specs.UniversalAlgebra
