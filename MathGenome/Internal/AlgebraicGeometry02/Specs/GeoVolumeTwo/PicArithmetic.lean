import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicInseparable

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
noncomputable section

namespace GeoVolumeTwo.PicArithmetic

/-- The clopen pieces represent the distinct orbits. A finite field of definition
gives the finite list of geometric translates via all embeddings into a geometric
field, including when the field of definition has an inseparable part. -/
def OrbitCover {k : Type u} [Field k] {A D X : SchemeOverRing k} [GrpObj A]
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T) (R : Representation (groupUnit A) X) : Prop :=
  ∃ (I : Type u) (Y : I → SchemeOverRing k) (i : ∀ c, Y c ⟶ X),
    (∀ c, IsOpenImmersion (i c).left ∧ IsClosedImmersion (i c).left) ∧
    (∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left)) ∧
    (∀ x : X.left, ∃ c, x ∈ Set.range (i c).left) ∧
    ∀ c, ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.Finite k E)
      (a : P A (test k E)), ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F]
        (x : test k F ⟶ X), (∃ y, y ≫ i c = x) ↔
          ∃ (σ : E →ₐ[k] F) (b : test k F ⟶ D),
            R.classify _ x = product (pull (arrow σ) a) (j _ b)

end GeoVolumeTwo.PicArithmetic

namespace Specs.GeoVolumeTwo.PicArithmetic
open _root_.GeoVolumeTwo.PicArithmetic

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
    ∃ (X : SchemeOverRing k) (R : Representation (groupUnit A) X) (_ : GrpObj X),
      (∀ T (x y : T ⟶ X), R.classify T (x * y) = product (R.classify T x) (R.classify T y)) ∧
      OrbitCover j R ∧
      ∃ e : D ⟶ X, IsMonHom e ∧ IsOpenImmersion e.left ∧ IsClosedImmersion e.left ∧
        (∀ T (b : T ⟶ D), R.classify T (b ≫ e) = j T b) ∧
        Set.range e.left = connectedComponent ((groupUnit X).left (IsLocalRing.closedPoint k))

end Specs.GeoVolumeTwo.PicArithmetic
