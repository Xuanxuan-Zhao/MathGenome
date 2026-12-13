import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicTrivial

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SchemeFoundations.LineBundles (tensorLineBundle dualLineBundle trivialLineBundle pullbackLineBundle pullbackUnitIso)
open scoped MonObj GrpObj
open GeoVolumeTwo GeoVolumeTwo.Rigid
universe u
noncomputable section
namespace GeoVolumeTwo.TranslationKernel
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A]

def family (L : LineBundle A.left) : Pair (groupUnit A) A :=
  normalize (groupUnit A) A (tensorLineBundle (pullbackLineBundle (groupMul A).left L)
    (dualLineBundle (pullbackLineBundle (fst A A).left L)))

def phi (L : LineBundle A.left) {T : SchemeOverRing k} (x : T ⟶ A) :
    PicRigid (groupUnit A) T :=
  pull x (classOfPair (family A L))

def neutral (T : SchemeOverRing k) : PicRigid (groupUnit A) T :=
  classOfPair ⟨trivialLineBundle _, pullbackUnitIso _⟩

end GeoVolumeTwo.TranslationKernel

namespace Specs.GeoVolumeTwo.TranslationKernel
open _root_.GeoVolumeTwo.TranslationKernel

def homomorphism : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (L : LineBundle A.left) (T : SchemeOverRing k),
      phi A L (1 : T ⟶ A) = neutral A T ∧
      (∀ x y : T ⟶ A, phi A L (x * y) = product (phi A L x) (phi A L y)) ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ T) (x : T ⟶ A),
        phi A L (f ≫ x) = pull f (phi A L x)

def closedKernel : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (L : LineBundle A.left), ∃ (K : SchemeOverRing k) (_ : GrpObj K) (i : K ⟶ A),
      IsMonHom i ∧ IsClosedImmersion i.left ∧
      ∀ (T : SchemeOverRing k) (x : T ⟶ A),
        (∃! y : T ⟶ K, y ≫ i = x) ↔ phi A L x = neutral A T

end Specs.GeoVolumeTwo.TranslationKernel
