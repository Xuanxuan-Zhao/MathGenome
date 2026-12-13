import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DualSmooth
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolarLocus
open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
namespace Specs.GeoVolumeTwo.PolarOpen

def result : Prop :=
  ∀ {k : Type u} [Field k] (A D : SchemeOverRing k) [GrpObj A] [GrpObj D],
    IsAbelianVariety A → ∀ q : A ⟶ D, Flat q.left → Surjective q.left →
    IsProper D.hom → GeometricallyIrreducible D.hom →
    schemeDimension D.left = schemeDimension A.left →
    ∀ j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T,
    (∀ T, Function.Injective (j T)) →
    (∀ T, j T 1 = neutral A T) →
    (∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b)) →
    (∀ T b c, j T (b * c) = product (j T b) (j T c)) →
    ∀ (T : SchemeOverRing k) (N : P A T),
      (∃ (Z : SchemeOverRing k) (i : Z ⟶ T) (d : Z ⟶ D),
        IsClosedImmersion i.left ∧ IsOpenImmersion i.left ∧
        ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : U ⟶ D),
          (∃ l : U ⟶ Z, l ≫ i = f ∧ l ≫ d = b) ↔ pull f N = j U b) ∧
      ((∃ b : T ⟶ D, N = j T b) ↔
        ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F]
          (f : test k F ⟶ T), ∃ b : test k F ⟶ D, pull f N = j _ b)

end Specs.GeoVolumeTwo.PolarOpen
