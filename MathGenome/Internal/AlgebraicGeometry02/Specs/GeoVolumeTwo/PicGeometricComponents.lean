import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolarOpen
open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
noncomputable section
namespace GeoVolumeTwo.PicComponents
open MonoidalCategory CartesianMonoidalCategory
variable {k : Type u} [Field k] {A D : SchemeOverRing k} [GrpObj A]

def translate (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (a : P A (𝟙_ (SchemeOverRing k))) (T : SchemeOverRing k) (b : T ⟶ D) : P A T :=
  product (pull (toUnit T) a) (j T b)

end GeoVolumeTwo.PicComponents

namespace Specs.GeoVolumeTwo.PicGeometricComponents
open MonoidalCategory GeoVolumeTwo.PicComponents
def result : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (A D : SchemeOverRing k) [GrpObj A] [GrpObj D],
    IsAbelianVariety A → ∀ q : A ⟶ D, Flat q.left → Surjective q.left →
    IsProper D.hom → GeometricallyIrreducible D.hom →
    schemeDimension D.left = schemeDimension A.left →
    ∀ j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T,
    (∀ T, Function.Injective (j T)) →
    (∀ T, j T 1 = neutral A T) →
    (∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b)) →
    (∀ T b c, j T (b * c) = product (j T b) (j T c)) →
    ∃ (X : SchemeOverRing k) (R : Representation (groupUnit A) X)
      (I : Type u) (a : I → P A (𝟙_ (SchemeOverRing k))) (i : I → (D ⟶ X)),
      (∀ c, IsOpenImmersion (i c).left ∧ IsClosedImmersion (i c).left) ∧
      (∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left)) ∧
      (∀ x : X.left, ∃ c, x ∈ Set.range (i c).left) ∧
      (∀ c T (b : T ⟶ D), R.classify T (b ≫ i c) = translate j (a c) T b) ∧
      (∀ z : P A (𝟙_ (SchemeOverRing k)), ∃ c, ∀ T,
        Set.range (translate j z T) = Set.range (translate j (a c) T)) ∧
      ∃ e : D ⟶ X, IsOpenImmersion e.left ∧ IsClosedImmersion e.left ∧
        (∀ T (b : T ⟶ D), R.classify T (b ≫ e) = j T b) ∧
        Set.range e.left = connectedComponent (e.left ((groupUnit D).left
          (IsLocalRing.closedPoint k)))

end Specs.GeoVolumeTwo.PicGeometricComponents
