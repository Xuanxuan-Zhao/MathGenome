import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolarFamily
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicTangent
import Mathlib.Algebra.TrivSqZeroExt.Basic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
namespace Specs.GeoVolumeTwo.DualSmooth

/-- The quotient and the natural monomorphism are used through their
properties from OrbitQuotient and PolarFamily. The last clause expresses
bijectivity on tangent spaces by unique lifting of dual-number classes.
It applies over every extension field. -/
def result : Prop :=
  ∀ {k : Type u} [Field k] (A D : SchemeOverRing k) [GrpObj A] [GrpObj D],
    IsAbelianVariety A → ∀ q : A ⟶ D, Flat q.left → Surjective q.left →
    IsProper D.hom → GeometricallyIrreducible D.hom →
    schemeDimension D.left = schemeDimension A.left →
    ∀ j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T,
    (∀ T, Function.Injective (j T)) →
    (∀ T, j T 1 = neutral A T) →
    (∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b)) →
    Smooth D.hom ∧ IsAbelianVariety D ∧ ClassicallyProjective D.hom ∧
    ∀ (F : Type u) [Field F] [Algebra k F],
      let r := arrow ((TrivSqZeroExt.fstHom F F F).restrictScalars k)
      ∀ z : P A (test k (TrivSqZeroExt F F)), pull r z = neutral A (test k F) →
        ∃! v : test k (TrivSqZeroExt F F) ⟶ D, r ≫ v = 1 ∧ j _ v = z
end Specs.GeoVolumeTwo.DualSmooth
