import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DerivedCoinduction
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

namespace Specs.GeoVolumeTwo
open CategoryTheory
open Specs.DerivedFormalization.Cochains
open Specs.DerivedFormalization.DerivedRestriction
open Specs.DerivedFormalization.CoinductionComplex
open Specs.DerivedFormalization.DerivedCoinduction
open ModuleCat.CoextendScalars (equiv)

attribute [local instance] HasDerivedCategory.standard
universe v u w

/-- DAG06, affine adjunction. Both functors preserve every lower bound,
so the same adjunction restricts to the full bounded-below subcategories.
The unbounded calculation works even without perfectness or finiteness. -/
def coinductionType : Prop :=
  ∀ {A : Type u} {B : Type w} [CommRing A] [CommRing B] (f : A →+* B),
    ∃ G : Coinduction.{max u v} f,
      (∀ (I : compValue.{max u v w} A) (n : ℤ)
          (z : ((coinduceValue.{max u v} f).obj I).X n),
        (evaluationValue.{max u v} f I).f n z = equiv f (I.X n) z (1 : B) ∧
        ∀ b b' : B, equiv f (I.X n) (b • z) b' = equiv f (I.X n) z (b' * b)) ∧
      (∀ Y : derivedValue.{max u v w} A,
        ∃ I : compValue.{max u v w} A, I.IsKInjective ∧ Nonempty (Y ≅ (qValue A).obj I)) ∧
      (∀ (Y : derivedValue.{max u v w} A) (I : compValue.{max u v w} A)
          (i : Y ≅ (qValue A).obj I) (h : I.IsKInjective),
        (derivedRestrictScalarsValue f).map (G.modelIso f I i h).inv ≫
          G.adjunction.counit.app Y = evaluation.{max u v} f I ≫ i.inv) ∧
      (∀ (X : derivedValue.{max u v w} B) (n : ℤ), X.IsGE n →
        ((derivedRestrictScalarsValue f).obj X).IsGE n) ∧
      ∀ (Y : derivedValue.{max u v w} A) (n : ℤ), Y.IsGE n →
        (G.functor.obj Y).IsGE n ∧
        ∃ I : compValue.{max u v w} A, I.IsStrictlyGE n ∧
          (∀ j : ℤ, Injective (I.X j)) ∧ I.IsKInjective ∧
          Nonempty (Y ≅ (qValue A).obj I) ∧
          ((coinduceValue.{max u v} f).obj I).IsStrictlyGE n

end Specs.GeoVolumeTwo
