import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitelyGeneratedMonadAlgebras

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The kernel pair of `q` is a finitely generated congruence with quotient `q`
if a finitely generated subalgebra of its relation object already suffices
to exhibit `q` as a coequalizer. -/
def IsFinitelyGeneratedCongruence
    {C : Type u} [Category.{v} C] {T : Monad C} {A B R : T.Algebra}
    (q : A ⟶ B) (r s : R ⟶ A) : Prop :=
  ∃ k : IsKernelPair q r s,
    Nonempty (IsColimit (Cofork.ofπ q k.w)) ∧
      ∃ (R₀ : T.Algebra) (m : R₀ ⟶ R),
        Mono m ∧ Specs.UniversalAlgebra.IsFinitelyGeneratedValue.{w} R₀ ∧
          ∃ h : (m ≫ r) ≫ q = (m ≫ s) ≫ q,
            Nonempty (IsColimit (Cofork.ofπ q h))

/-- The algebra `B` is a quotient of a free algebra on a finitely presentable
base object by a finitely generated congruence. -/
def IsQuotientOfFreeByFinitelyGeneratedCongruence
    {C : Type u} [Category.{v} C] {T : Monad C} (B : T.Algebra) : Prop :=
  ∃ (P : C) (_ : IsFinitelyPresentable.{w} P) (q : T.free.obj P ⟶ B)
    (R : T.Algebra) (r s : R ⟶ T.free.obj P),
    IsFinitelyGeneratedCongruence.{w} q r s

/-- The algebra `B` is the coequalizer of a pair of maps between free algebras
on finitely presentable base objects. -/
def IsCoequalizerOfFreeFinitelyPresentableAlgebras
    {C : Type u} [Category.{v} C] {T : Monad C} (B : T.Algebra) : Prop :=
  ∃ (P Q : C) (_ : IsFinitelyPresentable.{w} P) (_ : IsFinitelyPresentable.{w} Q)
    (r s : T.free.obj Q ⟶ T.free.obj P) (q : T.free.obj P ⟶ B)
    (h : r ≫ q = s ≫ q), Nonempty (IsColimit (Cofork.ofπ q h))

end UniversalAlgebra

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits _root_.UniversalAlgebra

universe w v u

/-- Result B11. Finite presentability, a quotient by a finitely generated
congruence, and a coequalizer presentation by finitely presentable free
algebras are equivalent for the same algebra `B`. -/
def finitePresentabilityForRegularFinitaryMonads : Prop :=
  ∀ {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (T.map f)) →
    ∀ B : T.Algebra,
      (IsFinitelyPresentable.{w} B ↔ IsQuotientOfFreeByFinitelyGeneratedCongruence.{w} B) ∧
      (IsQuotientOfFreeByFinitelyGeneratedCongruence.{w} B ↔
        IsCoequalizerOfFreeFinitelyPresentableAlgebras.{w} B)

end Specs.UniversalAlgebra
