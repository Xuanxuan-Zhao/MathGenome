import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.CotangentBaseChange

open CategoryTheory CategoryTheory.Limits
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.CotangentBaseChange
open Specs.DerivedFormalization.Affine.Tensor (restrict)
open Specs.GeoVolumeTwo.DgModels
open Specs.GeoVolumeTwo.DgCotangent
open Specs.GeoVolumeTwo.DAG01
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

universe u v
namespace Specs.GeoVolumeTwo.DgCotensor
noncomputable section

abbrev omega {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} (f : A ⟶ B) :=
  differentials f

/-- Pullback along B ← P → Q restricts along the quasi-isomorphism
and then uses derived scalar extension. -/
def derived : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C Q : CDGA.{u,v} k} {f : A ⟶ B}
    (R : SemifreeResolution f) (a : A ⟶ C) (p : R.obj ⟶ Q) (q : C ⟶ Q),
    IsPushout R.base a p q →
    let M := (omega R.base).module
    let L := cotangent R
    let U := restrict R.augmentation L
    Nonempty ((DerivedTensor.derivedExtension R.augmentation).obj (represented M) ≅
      represented L) ∧
    Nonempty (represented M ≅ represented U) ∧
    ∃ hs : SemifreeExtension q,
      Nonempty ((DerivedTensor.derivedExtension p).obj (represented U) ≅
        represented ((identityModel omega q hs).module (signedTensor k)))

abbrev square {k : Type u} [Field k] [CharZero k] {A B C : CDGA.{u,v} k}
    (f : A ⟶ B) (a : A ⟶ C) : PushoutCocone f a :=
  PushoutCocone.mk ((coproduct k).inl f a) ((coproduct k).inr f a)
    ((coproduct k).formulas f a).base

def ordinary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B C : Type v)
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [IsScalarTower k A B] [IsScalarTower k A C],
    (∀ i : ℕ, IsZero (DgTor.tor A B C (i+1))) →
    ∀ R : SemifreeResolution (stalkMap k A B),
      let a := stalkMap k A C
      let Y := square (stalkMap k A B) a
      ∃ F : FlatComparison (signedTensor k) omega R.augmentation (square R.base a) Y,
        Nonempty ((DerivedTensor.derivedExtension Y.inl).obj (represented (cotangent R)) ≅
          represented (F.model.module (signedTensor k)))

def flat : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C : CDGA.{u,v} k}
    {f : A ⟶ B} (R : SemifreeResolution f) (a : A ⟶ C), OrdinaryFlat a →
    ∀ (X : PushoutCocone R.base a) (Y : PushoutCocone f a),
    Nonempty (IsColimit X) → Nonempty (IsColimit Y) →
    ∃ F : FlatComparison (signedTensor k) omega R.augmentation X Y,
      Nonempty ((DerivedTensor.derivedExtension Y.inl).obj (represented (cotangent R)) ≅
        represented (F.model.module (signedTensor k)))

end
end Specs.GeoVolumeTwo.DgCotensor
