import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TranslationFinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.OrbitQuotient
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RigidPic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Rigid
open GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.PolarFamily

/-- For any presentation of the orbit quotient by the translation kernel,
the descended pair induces a natural injective group map on every test scheme.
The construction works whenever this torsor exists, even without ampleness. -/
def descent : Prop :=
  ∀ {k : Type u} [Field k] {A K D : SchemeOverRing k} [GrpObj A] [GrpObj K] [GrpObj D],
    IsAbelianVariety A → ∀ (L : LineBundle A.left) (i : K ⟶ A) (q : A ⟶ D),
    IsMonHom i → IsClosedImmersion i.left →
    (∀ (T : SchemeOverRing k) (x : T ⟶ A),
      (∃! y : T ⟶ K, y ≫ i = x) ↔ phi A L x = neutral A T) →
    IsMonHom q → Flat q.left → Surjective q.left → LocallyOfFinitePresentation q.left →
    (∀ (V : SchemeOverRing k) (x y : V ⟶ A),
      x ≫ q = y ≫ q ↔ ∃ h : V ⟶ K, (h ≫ i) * x = y) →
    ∃ P : Pair (groupUnit A) D,
      EquivPair (pullPair q P) (family A L) ∧
      ∀ T : SchemeOverRing k,
        let j := fun b : T ⟶ D => pull b (classOfPair P)
        Function.Injective j ∧ j 1 = neutral A T ∧
        (∀ b c, j (b * c) = product (j b) (j c)) ∧
        (∀ x : T ⟶ A, j (x ≫ q) = phi A L x) ∧
        ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : T ⟶ D),
          pull (f ≫ b) (classOfPair P) = pull f (j b)
end Specs.GeoVolumeTwo.PolarFamily
