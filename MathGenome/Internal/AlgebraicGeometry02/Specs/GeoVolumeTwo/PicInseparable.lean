import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicGeometricComponents
import Mathlib.FieldTheory.PurelyInseparable.Basic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
noncomputable section

namespace GeoVolumeTwo.PicInseparable
variable {k : Type u} [Field k]

abbrev sepMap (k E : Type u) [Field k] [Field E] [Algebra k E] :=
  arrow (separableClosure k E).val

/-- The universal class on X over S gives a clopen subfunctor on the slice.
After pullback along p the subfunctor is precisely the specified translate. -/
def Descends {A D S B : SchemeOverRing k} [GrpObj A]
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (p : B ⟶ S) (a : P A B) : Prop :=
  ∃ (X : SchemeOverRing k) (s : X ⟶ S) (L : P A X),
    (∀ (T : SchemeOverRing k) (x y : T ⟶ X), x ≫ s = y ≫ s →
      pull x L = pull y L → x = y) ∧
    (∀ (T : SchemeOverRing k) (t : T ⟶ S) (N : P A T),
      ∃ (Z : SchemeOverRing k) (r : Z ⟶ T), IsOpenImmersion r.left ∧
        IsClosedImmersion r.left ∧ ∀ (U : SchemeOverRing k) (f : U ⟶ T),
          (∃ l, l ≫ r = f) ↔ ∃ x : U ⟶ X, x ≫ s = f ≫ t ∧ pull x L = pull f N) ∧
    ∀ (T : SchemeOverRing k) (t : T ⟶ B) (N : P A T),
      (∃ x : T ⟶ X, x ≫ s = t ≫ p ∧ pull x L = N) ↔
        ∃ b : T ⟶ D, N = product (pull t a) (j T b)

end GeoVolumeTwo.PicInseparable

namespace Specs.GeoVolumeTwo.PicInseparable
open _root_.GeoVolumeTwo.PicInseparable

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
    ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosure k F] (z : P A (test k F)),
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.Finite k E)
      (i : E →ₐ[k] F) (a : P A (test k E)), pull (arrow i) a = z ∧ Descends j (sepMap k E) a

end Specs.GeoVolumeTwo.PicInseparable
