import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicTrivial

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Rigid
universe u

namespace Specs.GeoVolumeTwo.PolarLocus

/-- The functorial pullback of a proper scheme embedded in the rigidified
Picard functor. The closed immersion makes each indicated lift unique. -/
def result : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (D : SchemeOverRing k), IsProper D.hom →
    ∀ j : ∀ V : SchemeOverRing k, (V ⟶ D) → PicRigid (groupUnit A) V,
    (∀ V, Function.Injective (j V)) →
    (∀ (V U : SchemeOverRing k) (g : U ⟶ V) b, j U (g ≫ b) = pull g (j V b)) →
    ∀ (T : SchemeOverRing k) (N : PicRigid (groupUnit A) T),
      ∃ (Z : SchemeOverRing k) (i : Z ⟶ T) (d : Z ⟶ D), IsClosedImmersion i.left ∧
        ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : U ⟶ D),
          (∃ l : U ⟶ Z, l ≫ i = f ∧ l ≫ d = b) ↔ pull f N = j U b

end Specs.GeoVolumeTwo.PolarLocus
